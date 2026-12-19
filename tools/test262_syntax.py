"""Feed unmodified Test262 files to RunRealm --syntax-files. Never execute JS."""
import argparse
import collections
import concurrent.futures
import contextlib
import os
from pathlib import Path
import re
import selectors
import signal
import subprocess
import sys
import threading
import time


RUNNER = ["lean", "-s", "65536", "--run", "tools/RunRealm.lean", "--syntax-files"]
STATUSES = {"accepted", "rejected", "unresolved", "conflict", "gap"}


def cases(directory, negative, *, eligible=None, subtrees=()):
    # The language suite at e4a5a93 uses inline flags and a block negative
    # mapping. Fail on unrecognized shapes rather than guessing a mode.
    groups = collections.defaultdict(list)
    roots = [directory / name for name in sorted(set(subtrees))] or [directory]
    files = (path for root in roots for path in root.rglob("*.js"))
    for path in sorted(files, key=lambda p: p.as_posix()):
        if "_FIXTURE" in path.name:
            continue
        raw = path.read_bytes()
        block = re.search(rb"/\*---(.*?)---\*/", raw, re.S)
        if block is None:
            raise ValueError(f"Missing Test262 front matter in {path}")
        meta = block[1]
        failure = re.search(rb"(?m)^negative:[ \t]*\r?$", meta)
        phase = re.search(rb"(?m)^ +phase: *(\w+)\s*$", meta)
        if bool(failure) != bool(phase) or bool(failure) != bool(re.search(rb"(?m)^negative:", meta)):
            raise ValueError(f"Unrecognized negative metadata in {path}")
        parse_error = bool(phase and phase[1] == b"parse")
        if parse_error and not re.search(rb"(?m)^ +type: *SyntaxError\s*$", meta):
            raise ValueError(f"Unexpected parse error type in {path}")
        if parse_error != negative:
            continue
        field = re.search(rb"(?m)^flags: *(.*)$", meta)
        flags = set()
        if field:
            values = re.fullmatch(rb"\[([^\]]*)\]\s*", field[1])
            # staging/sm also writes a YAML block sequence of plain names.
            listed = re.match(rb"(?m)\r?\n((?:[ \t]+- *[A-Za-z]+[ \t]*\r?\n?)+)", meta[field.end():]) \
                if not field[1].strip() else None
            if values:
                flags = {x.strip() for x in values[1].split(b",")}
            elif listed and not re.match(rb"[ \t]", meta[field.end() + listed.end():]):
                flags = set(re.findall(rb"(?m)^[ \t]+- *([A-Za-z]+)", listed[1]))
            else:
                raise ValueError(f"Unrecognized flags in {path}")
        if b"module" in flags:
            modes = ["module"]
        elif b"onlyStrict" in flags:
            modes = ["strict"]
        elif flags & {b"noStrict", b"raw"}:
            modes = ["script"]
        else:
            modes = ["script", "strict"]
        if eligible and not eligible(raw, meta, flags, len(modes)):
            continue
        for mode in modes:
            groups[path.parent].append((len(raw) - block.end(), len(raw), path, mode))
    if not groups:
        return
    # First cover distinct directories, taking the shortest body in each.
    for group in groups.values():
        group.sort()
    for index in range(max(map(len, groups.values()))):
        for group in groups.values():
            if index < len(group):
                yield group[index][2:]


def check_once(label, timeout, runner=None):
    try:
        result = subprocess.run(runner or RUNNER, input=label + "\n", stdout=subprocess.PIPE,
                                text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout"
    line = result.stdout.rstrip("\n")
    if result.returncode or not line.startswith(label + "\t"):
        return "runner-error"
    return line[len(label) + 1:]


class SyntaxWorker:
    """One outstanding mode at a time. A failed stream is never reused."""

    def __init__(self, runner=None, statuses=None):
        self.runner = RUNNER if runner is None else runner
        self.statuses = STATUSES if statuses is None else statuses
        self.process = None

    def close(self, force=False):
        proc, self.process = self.process, None
        if proc is None:
            return
        with proc:
            if not force:
                proc.stdin.close()  # EOF lets RunRealm exit its read loop.
                try:
                    proc.wait(timeout=2)
                    return
                except subprocess.TimeoutExpired:
                    pass
            if proc.poll() is None:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                except PermissionError:
                    # macOS can report EPERM for an exiting process group.
                    proc.kill()

    def exchange(self, label, deadline):
        if self.process is None:
            self.process = subprocess.Popen(self.runner, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                            bufsize=0, start_new_session=True)
            os.set_blocking(self.process.stdin.fileno(), False)
            os.set_blocking(self.process.stdout.fileno(), False)
        proc = self.process
        # A partial line must not defeat the deadline. Wait for raw bytes
        # rather than calling a buffered readline after the first byte.
        request = memoryview((label + "\n").encode("utf-8"))
        max_reply = len(request) + 1 + max(map(len, self.statuses))
        reply = bytearray()
        with selectors.DefaultSelector() as ready:
            ready.register(proc.stdin, selectors.EVENT_WRITE)
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0 or not ready.select(remaining):
                    raise TimeoutError
                try:
                    if request:
                        sent = os.write(proc.stdin.fileno(), request)
                        request = request[sent:]
                        if not request:
                            ready.unregister(proc.stdin)
                            ready.register(proc.stdout, selectors.EVENT_READ)
                        continue
                    chunk = os.read(proc.stdout.fileno(), 8192)
                except BlockingIOError:
                    continue
                if not chunk:
                    raise EOFError
                reply.extend(chunk)
                if len(reply) > max_reply:
                    raise ValueError("oversized runner reply")
                if b"\n" in chunk:
                    break
        prefix, _, status = reply.decode("utf-8")[:-1].rpartition("\t")
        if prefix != label or status not in self.statuses or proc.poll() is not None:
            raise ValueError("invalid runner reply")
        return status

    def check(self, label, timeout):
        try:
            return self.exchange(label, time.monotonic() + timeout)
        except TimeoutError:
            self.close(force=True)
            return "timeout"
        except (OSError, EOFError, ValueError):
            self.close(force=True)
            return "runner-error"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--kind", choices=["positive", "negative"], required=True,
                        help="positive includes run-time and resolution errors that must parse")
    parser.add_argument("--annex-b", action="store_true",
                        help="enable the browser grammar and browser early-error rules")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=int, default=180, help="seconds per file and mode")
    parser.add_argument("--runner", type=Path, help="path to a compiled ecma-run (requires --reuse)")
    parser.add_argument("--reuse", action="store_true",
                        help="keep one Lean process per worker, restarting it after failures")
    parser.add_argument("--timings", type=Path, metavar="TSV",
                        help="write mode, path, status and elapsed seconds, including any runner startup")
    parser.add_argument("--list", action="store_true", help="print selected modes and files only")
    args = parser.parse_args()
    if min(args.start, args.limit or 0) < 0 or min(args.timeout, args.jobs) < 1:
        parser.error("invalid range, timeout or job count")
    if args.runner and not args.reuse:
        parser.error("--runner requires --reuse")
    negative = args.kind == "negative"
    rows = list(cases(args.directory, negative))[args.start:][:args.limit]
    if not rows:
        parser.error("empty selection")
    if args.list:
        for path, mode in rows:
            print(mode, path, sep="\t")
        return 0

    command = [str(args.runner), "--syntax-files"] if args.runner else list(RUNNER)
    if args.annex_b:
        command.insert(-1, "--test262-annex-b")
    workers = []
    local = threading.local()

    def start_worker():
        local.worker = SyntaxWorker(command)
        workers.append(local.worker)

    def check(row):
        path, mode = row
        label = f"{mode}\t{path}"
        if any(c in str(path) for c in "\t\r\n"):
            raise ValueError(f"Path cannot be encoded in the runner protocol: {path!r}")
        started = time.monotonic()
        status = (local.worker.check(label, args.timeout) if args.reuse else
                  check_once(label, args.timeout, command))
        return label, status, time.monotonic() - started

    counts = collections.Counter()
    with contextlib.ExitStack() as stack:
        timings = None
        if args.timings:
            timings = stack.enter_context(args.timings.open("w", encoding="utf-8"))
            print("mode", "path", "status", "seconds", sep="\t", file=timings)
        try:
            init = start_worker if args.reuse else None
            with concurrent.futures.ThreadPoolExecutor(args.jobs, initializer=init) as pool:
                for label, status, elapsed in pool.map(check, rows):
                    print(label, status, sep="\t", flush=True)
                    if timings:
                        print(label, status, f"{elapsed:.6f}", sep="\t", file=timings, flush=True)
                    counts[status] += 1
        finally:
            for worker in workers:
                worker.close()
    expected = "rejected" if negative else "accepted"
    print(f"Expected {expected}, observed {dict(counts)}", file=sys.stderr)
    return int(counts[expected] != len(rows))


if __name__ == "__main__":
    sys.exit(main())
