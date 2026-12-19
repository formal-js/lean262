"""Run Script and Module modes using the real Test262 base harness."""
import argparse
import collections
import contextlib
from pathlib import Path
import re
import sys
import time

if __package__:
    from . import test262_pool as pool
    from . import test262_syntax as syntax
else:
    import test262_pool as pool
    import test262_syntax as syntax


STATUSES = {"resolution-error", "rejected", "normal", "matched", "mismatch", "completed", "duplicate", "missing",
            "throw", "pending", "pending-import", "unhandled-rejection", "invalid-tracker",
            "syntax-error", "unexpected", "search-error", "ready", "completed-unhandled-rejection"}


def required_helpers(meta):
    """Read ordered inline include lists. An unfamiliar form cannot match."""
    fields = re.findall(rb"(?m)^includes:[ \t]*(.*)$", meta)
    if not fields:
        return ()
    if len(fields) != 1:
        return None
    value = re.fullmatch(rb"\[([^\]]*)\]\s*", fields[0])
    if not value:
        return None
    names = [name.strip() for name in value[1].split(b",")]
    if names == [b""]:
        return ()
    if not all(re.fullmatch(rb"(?:[A-Za-z0-9_-]+/)?[A-Za-z0-9_-]+\.js", name) for name in names):
        return None
    return tuple(name.decode("ascii") for name in names)


ANY_HELPERS = object()  # Accept every well-formed include list; the caller groups modes by list.


def selection(directory, excluded, negative=False, asynchronous=False, module=False, helpers=(), subtrees=(),
              realms=False, with_helpers=False, raw_only=False, can_suspend=True, html_dda=False):
    # Select one harness profile. The realms profile only handles synchronous Scripts.
    # Each excluded mode is counted once, by its first applicable reason.
    # With ANY_HELPERS each mode keeps its own ordered include list, yielded when with_helpers is set.
    # A raw profile takes exactly the raw files, which run with no harness. AgentCanSuspend() is
    # host-defined: CanBlockIsTrue files need a host where it is true, CanBlockIsFalse files one
    # where it is false. Unflagged files run in the default host, where it is true.
    def eligible(raw, meta, flags, count):
        own = required_helpers(meta)
        phase = re.search(rb"(?m)^ +phase: *(\w+)\s*$", meta)
        permitted = {b"runtime", b"resolution"} if module else {b"runtime"}
        if negative != bool(phase and phase[1] in permitted):
            reason = "other-negative" if not negative else "other-phase"
        elif not negative and re.search(rb"(?m)^negative:", meta):
            reason = "other-negative"
        elif (b"module" in flags) != module:
            reason = "script" if module else "module"
        elif (b"async" in flags) != asynchronous:
            reason = "sync" if asynchronous else "async"
        elif (b"raw" in flags) != raw_only:
            reason = "not-raw" if raw_only else "raw"
        elif flags - {b"generated", b"module", b"noStrict", b"onlyStrict", b"async", b"raw",
                      b"CanBlockIsTrue", b"CanBlockIsFalse", b""}:
            reason = "other-flags"
        elif (b"CanBlockIsFalse" in flags if can_suspend else b"CanBlockIsFalse" not in flags):
            reason = "can-block"
        elif raw_only and own:
            reason = "includes"
        elif own is None or (helpers is not ANY_HELPERS and own != helpers):
            reason = "includes"
        elif not realms and "detachArrayBuffer.js" in own:
            reason = "host"
        elif realms and b"$262" not in raw and "detachArrayBuffer.js" not in own:
            reason = "no-realm-api"
        elif realms and re.search(rb"\$262(?!\s*\.\s*(?:createRealm|global|evalScript|detachArrayBuffer"
                                  + (rb"|IsHTMLDDA" if html_dda else rb"") + rb")\b)", raw):
            reason = "other-host-api"
        elif (not realms and b"$262" in raw) or (not asynchronous and b"$DONE" in raw):
            reason = "host"
        else:
            return True
        excluded[reason] += count
        return False

    for path, mode in syntax.cases(directory, False, eligible=eligible, subtrees=subtrees):
        meta = re.search(rb"/\*---(.*?)---\*/", path.read_bytes(), re.S)[1] if negative or with_helpers else None
        if negative:
            typ = re.findall(rb"(?m)^ +type: *([A-Za-z][A-Za-z0-9]*)\s*$", meta)
            if len(typ) != 1:
                raise ValueError(f"Unrecognized exception type in {path}")
            if module:
                phase = re.search(rb"(?m)^ +phase: *(\w+)\s*$", meta)
                mode += "/" + phase[1].decode("ascii")
            mode += "/" + typ[0].decode("ascii")
        yield (path, mode, required_helpers(meta)) if with_helpers else (path, mode)


def execute(worker, rows, timeout, setup_timeout, timings, negative=False, asynchronous=False):
    counts = collections.Counter()
    if timings:
        print("mode", "path", "status", "seconds", sep="\t", file=timings)
    for path, mode in rows:
        if any(c in str(path) for c in "\t\r\n"):
            raise ValueError(f"Invalid input path {path!r}")
        if worker.process is None:
            start = time.monotonic()
            status = worker.check("ready\t-", setup_timeout)
            elapsed = time.monotonic() - start
            print(f"Harness {status} in {elapsed:.3f}s", file=sys.stderr, flush=True)
            if status != "ready":
                return 2
        label = f"{mode}\t{path}"
        start = time.monotonic()
        status = worker.check(label, timeout)
        elapsed = time.monotonic() - start
        if status == "ready":
            worker.close(force=True)
            status = "runner-error"
        print(label, status, sep="\t", flush=True)
        if timings:
            print(label, status, f"{elapsed:.6f}", sep="\t", file=timings, flush=True)
        counts[status] += 1
    expected = "completed" if asynchronous else "matched" if negative else "normal"
    print(f"Expected {expected}, observed {dict(counts)}", file=sys.stderr)
    return int(counts[expected] != len(rows))


def execute_pool(rows, profile, args):
    estimates = pool.read_estimates(args.order)
    tasks = [(profile, path, mode, estimates.get(pool.test_key(mode, path), pool.UNKNOWN_ESTIMATE))
             for path, mode in rows]
    counts = collections.Counter()
    with contextlib.ExitStack() as stack:
        timings = stack.enter_context(args.timings.open("w", encoding="utf-8")) if args.timings else None
        if timings:
            print("mode", "path", "status", "seconds", sep="\t", file=timings, flush=True)

        def report(task, status, seconds):
            label = f"{task[2]}\t{task[1]}"
            print(label, status, sep="\t", flush=True)
            if timings:
                print(label, status, f"{seconds:.6f}", sep="\t", file=timings, flush=True)
            counts[status] += 1

        limit = args.memory_limit * 2**30 if args.memory_limit else None
        pool.run(tasks, args.jobs, args.timeout, args.setup_timeout, report, memory_limit=limit,
                 log=lambda message: print(message, file=sys.stderr, flush=True))
    print(f"Expected {profile.expected}, observed {dict(counts)}", file=sys.stderr)
    return int(counts[profile.expected] != len(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path, help="Test262 root containing harness and test")
    parser.add_argument("--area", choices=["language", "built-ins", "annexB"], default="language",
                        help="which part of the ECMAScript suite to sample")
    parser.add_argument("--subtree", action="append", default=[], metavar="NAME",
                        help="restrict to a direct subdirectory of the selected area, repeat to combine")
    parser.add_argument("--annex-b", action="store_true",
                        help="enable the browser grammar and legacy built-ins (automatic for annexB)")
    parser.add_argument("--kind", choices=[
        "positive", "scheduled", "realms", "negative", "async", "module", "async-module", "module-negative"],
        default="positive",
        help="scheduled drains jobs after a Script, realms runs synchronous Scripts using the realm, Script evaluation and ArrayBuffer host APIs")
    parser.add_argument("--runner", type=Path, help="compiled ecma-run, defaults to lean --run")
    parser.add_argument("--include", action="append", default=[], metavar="HELPER.js",
                        help="require this exact ordered harness list, repeating for each helper")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--fuel", type=int, help="execution search limit, default 20000")
    parser.add_argument("--timeout", type=int, default=180, help="seconds per test mode")
    parser.add_argument("--setup-timeout", type=int, default=600, help="seconds per harness load")
    parser.add_argument("--timings", type=Path, metavar="TSV")
    parser.add_argument("--jobs", type=int, default=1,
                        help="runner processes; above 1 the timings are written in completion order")
    parser.add_argument("--order", type=Path, action="append", default=[], metavar="TSV",
                        help="earlier timings, start the slowest recorded modes first (implies the pool)")
    parser.add_argument("--memory-limit", type=float, metavar="GiB",
                        help="with the pool, stop a runner above this resident size and report memory-limit")
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    if min(args.start, args.limit or 0) < 0 or min(args.timeout, args.setup_timeout, args.jobs) < 1:
        parser.error("invalid range, timeout or job count")
    if args.fuel is not None and args.fuel < 1:
        parser.error("fuel must be positive")
    if any(not re.fullmatch(r"[A-Za-z0-9_-]+\.js", name) for name in args.include):
        parser.error("expected a harness JavaScript filename")
    excluded = collections.Counter()
    negative = args.kind in {"negative", "module-negative"}
    asynchronous = args.kind in {"async", "async-module"}
    module = args.kind in {"module", "async-module", "module-negative"}
    directory = args.suite / "test" / args.area
    for name in args.subtree:
        if not re.fullmatch(r"[A-Za-z0-9_-]+", name) or not (directory / name).is_dir():
            parser.error(f"unknown subdirectory of {args.area}: {name!r}")
    eligible = list(selection(directory, excluded, negative, asynchronous,
                              module, tuple(args.include), args.subtree, realms=args.kind == "realms"))
    print(f"Eligible {len(eligible)} modes. Excluded among parse positives {dict(excluded)}",
          file=sys.stderr)
    rows = eligible[args.start:][:args.limit]
    if not rows:
        parser.error("empty selection")
    if args.list:
        for path, mode in rows:
            print(mode, path, sep="\t")
        return 0
    runner = [str(args.runner)] if args.runner else syntax.RUNNER[:-1]
    if args.annex_b or args.area == "annexB":
        runner.append("--test262-annex-b")
    if args.fuel is not None:
        runner.extend(["--test262-fuel", str(args.fuel)])
    libraries = [str(args.suite / "harness" / name) for name in ("assert.js", "sta.js")]
    if asynchronous:
        libraries.append(str(args.suite / "harness" / "doneprintHandle.js"))
    libraries.extend(str(args.suite / "harness" / name) for name in args.include)
    if args.kind == "scheduled":
        option = "--test262-scheduled"
    elif args.kind == "realms":
        option = "--test262-realms"
    elif module:
        option = "--test262-async-modules" if asynchronous else "--test262-modules"
    else:
        option = "--test262-async" if asynchronous else "--test262-files"
    expected = "completed" if asynchronous else "matched" if negative else "normal"
    if args.jobs > 1 or args.order or args.memory_limit:
        return execute_pool(rows, pool.Profile("runtime", runner + [option, *libraries], STATUSES, expected),
                            args)
    with contextlib.ExitStack() as stack:
        worker = syntax.SyntaxWorker(runner + [option, *libraries], STATUSES)
        stack.callback(worker.close)
        timings = stack.enter_context(args.timings.open("w", encoding="utf-8")) if args.timings else None
        return execute(worker, rows, args.timeout, args.setup_timeout, timings, negative, asynchronous)


if __name__ == "__main__":
    sys.exit(main())
