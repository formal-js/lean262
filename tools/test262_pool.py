"""Run Test262 modes on parallel runner processes without changing any verdict.

Every mode is still one request to a runner that has loaded exactly the harness
profile it needs, and every inconclusive outcome stays separate from a result.
Parallelism only changes which process answers and when. Tests share nothing
across requests (Runner/Series.lean proves each one starts from the identical
pre-test heap), so the order and the worker do not affect an answer.
"""
import collections
import re
import subprocess
import threading
import time

if __package__:
    from . import test262_syntax as syntax
else:
    import test262_syntax as syntax


# Outcomes that do not answer the question a mode asks.
INCONCLUSIVE = {"timeout", "runner-error", "setup-error", "memory-limit", "search-error"}

# Unknown modes run after known slow ones and before known fast ones.
UNKNOWN_ESTIMATE = 1.0
_TEST_PATH = re.compile(r"(?:^|/)test/((?:language|built-ins|annexB|intl402|staging|harness)/.*)$")


class Profile:
    """One runner command line: options, harness files and the expected status."""

    def __init__(self, key, command, statuses, expected, handshake=True):
        self.key = key
        self.command = list(command)
        self.statuses = statuses
        self.expected = expected
        self.handshake = handshake


def test_key(mode, path):
    """Identify a mode across suite checkouts by its path below test/."""
    match = _TEST_PATH.search(str(path).replace("\\", "/"))
    return mode, match[1] if match else str(path)


def read_estimates(paths):
    """Collect the largest recorded duration of each mode from earlier timing files."""
    estimates = {}
    for path in paths:
        with open(path, encoding="utf-8") as table:
            header = table.readline().rstrip("\n").split("\t")
            columns = {name: i for i, name in enumerate(header)}
            if not {"mode", "path", "seconds"} <= columns.keys():
                raise ValueError(f"{path} lacks mode, path and seconds columns")
            for line in table:
                cells = line.rstrip("\n").split("\t")
                key = test_key(cells[columns["mode"]], cells[columns["path"]])
                estimates[key] = max(estimates.get(key, 0.0), float(cells[columns["seconds"]]))
    return estimates


class _Worker(syntax.SyntaxWorker):
    def __init__(self, profile):
        super().__init__(profile.command, profile.statuses | {"ready"})
        self.profile = profile
        self.memory_killed = False


def _resident_kilobytes(pids):
    if not pids:
        return {}
    try:
        out = subprocess.run(["ps", "-o", "pid=,rss=", "-p", ",".join(map(str, pids))],
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, timeout=10).stdout
    except (OSError, subprocess.SubprocessError):
        return {}
    sizes = {}
    for line in out.splitlines():
        fields = line.split()
        if len(fields) == 2 and fields[0].isdigit() and fields[1].isdigit():
            sizes[int(fields[0])] = int(fields[1])
    return sizes


def run(tasks, jobs, timeout, setup_timeout, report, memory_limit=None, total_memory_limit=None,
        setup_attempts=2, log=None, poll_interval=0.1):
    """Run (profile, path, mode, estimate) tasks and call report(task, status, seconds) as each finishes.

    A thread keeps its process while the next mode uses the same profile. When
    that profile is exhausted it moves to the profile with the most estimated
    work left. Within a profile, modes run in decreasing estimated duration so
    the slowest ones do not finish last.
    """
    queues = collections.defaultdict(collections.deque)
    work = collections.Counter()
    for task in sorted(tasks, key=lambda t: -t[3]):
        queues[task[0].key].append(task)
        work[task[0].key] += task[3]
    lock = threading.Lock()
    workers = set()
    setup_failures = collections.Counter()
    stop = threading.Event()

    def take(current):
        with lock:
            if stop.is_set():
                return None
            if current is None or not queues[current]:
                live = [key for key, queue in queues.items() if queue]
                if not live:
                    return None
                current = max(live, key=lambda key: (work[key], len(queues[key])))
            task = queues[current].popleft()
            work[current] -= task[3]
            return task

    def finish(task, status, seconds):
        with lock:
            report(task, status, seconds)

    def thread_main():
        worker = None
        try:
            while True:
                task = take(worker.profile.key if worker else None)
                if task is None:
                    return
                profile, path, mode, _ = task
                if worker is None or worker.profile is not profile:
                    if worker is not None:
                        worker.close()
                        with lock:
                            workers.discard(worker)
                    worker = _Worker(profile)
                    with lock:
                        workers.add(worker)
                label = f"{mode}\t{path}"
                if any(c in str(path) for c in "\t\r\n"):
                    finish(task, "runner-error", 0.0)
                    continue
                if worker.process is None and profile.handshake:
                    with lock:
                        hopeless = setup_failures[profile.key] >= setup_attempts
                    if hopeless:
                        finish(task, "setup-error", 0.0)
                        continue
                    started = time.monotonic()
                    status = worker.check("ready\t-", setup_timeout)
                    if status != "ready":
                        worker.memory_killed = False
                        worker.close(force=True)
                        with lock:
                            setup_failures[profile.key] += 1
                        if log:
                            log(f"Harness {status} after {time.monotonic() - started:.3f}s for {profile.key}")
                        finish(task, "setup-error", 0.0)
                        continue
                started = time.monotonic()
                status = worker.check(label, timeout)
                elapsed = time.monotonic() - started
                if worker.memory_killed:
                    worker.memory_killed = False
                    worker.close(force=True)
                    status = "memory-limit"
                elif status == "ready":
                    worker.close(force=True)
                    status = "runner-error"
                finish(task, status, elapsed)
        finally:
            if worker is not None:
                worker.close()
                with lock:
                    workers.discard(worker)

    def guard():
        # Kill a runner above its own limit, or the largest one when all of them
        # together exceed the machine limit. The mode reports memory-limit.
        # Some modes allocate gigabytes per second, so poll often.
        while not stop.wait(poll_interval):
            with lock:
                live = {w.process.pid: w for w in workers if w.process is not None}
            sizes = _resident_kilobytes(list(live))
            victims = [pid for pid, kb in sizes.items() if memory_limit and kb * 1024 > memory_limit]
            if not victims and total_memory_limit and sum(sizes.values()) * 1024 > total_memory_limit:
                victims = [max(sizes, key=sizes.get)]
            for pid in victims:
                worker = live[pid]
                proc = worker.process
                if proc is None or proc.pid != pid:
                    continue
                worker.memory_killed = True
                if log:
                    log(f"Memory limit: killed runner {pid} at {sizes[pid] / 1048576:.1f} GiB")
                try:
                    proc.kill()
                except OSError:
                    pass

    threads = [threading.Thread(target=thread_main, name=f"test262-{i}") for i in range(max(1, jobs))]
    monitor = threading.Thread(target=guard, name="test262-memory", daemon=True)
    monitor.start()
    for thread in threads:
        thread.start()
    try:
        for thread in threads:
            while thread.is_alive():
                thread.join(0.5)
    except KeyboardInterrupt:
        stop.set()
        with lock:
            for worker in list(workers):
                worker.memory_killed = False
                if worker.process is not None:
                    try:
                        worker.process.kill()
                    except OSError:
                        pass
        for thread in threads:
            thread.join()
        raise
    finally:
        stop.set()
