"""Run every Test262 mode the runner has a harness profile for and account for every other mode.

A profile is one runner command line: the Test262 mode option, the browser
grammar for annexB, and the exact ordered harness list of the test. Each mode
is selected by test262_runtime.selection or, for parse-negative modes, by
test262_syntax.cases, so verdicts mean exactly what they mean in those drivers.
Modes that no profile selects are written to a separate table with a reason.
"""
import argparse
import collections
import contextlib
from pathlib import Path
import re
import sys
import time

if __package__:
    from . import test262_pool as pool
    from . import test262_runtime as runtime
    from . import test262_syntax as syntax
else:
    import test262_pool as pool
    import test262_runtime as runtime
    import test262_syntax as syntax


AREAS = ["language", "built-ins", "annexB", "intl402", "staging", "harness"]
# Passing statuses follow INTERPRETING.md. A Script passes unless it produces an uncaught
# exception. HostPromiseRejectionTracker only notifies the host, so an unhandled rejection is
# not a failure. An async test passes when it prints the completion message exactly once.
SCRIPT_PASS = frozenset({"normal", "unhandled-rejection"})
ASYNC_PASS = frozenset({"completed", "completed-unhandled-rejection"})
# kind: (negative, asynchronous, module, realms, runner option, passing statuses, host options, raw)
KINDS = {
    "scheduled": (False, False, False, False, "--test262-scheduled", SCRIPT_PASS, [], False),
    "cannot-suspend": (False, False, False, False, "--test262-scheduled", SCRIPT_PASS,
                       ["--test262-cannot-suspend"], False),
    "raw": (False, False, False, False, "--test262-scheduled", SCRIPT_PASS, ["--test262-raw"], True),
    "realms": (False, False, False, True, "--test262-realms", frozenset({"normal"}), [], False),
    # B.3.6: the browser host supplies one object with [[IsHTMLDDA]] as $262.IsHTMLDDA.
    "html-dda": (False, False, False, True, "--test262-realms", frozenset({"normal"}),
                 ["--test262-html-dda"], False),
    "negative": (True, False, False, False, "--test262-files", frozenset({"matched"}), [], False),
    "async": (False, True, False, False, "--test262-async", ASYNC_PASS, [], False),
    "module": (False, False, True, False, "--test262-modules", frozenset({"normal"}), [], False),
    "raw-module": (False, False, True, False, "--test262-modules", frozenset({"normal"}),
                   ["--test262-raw"], True),
    "async-module": (False, True, True, False, "--test262-async-modules", ASYNC_PASS, [], False),
    "module-negative": (True, False, True, False, "--test262-modules", frozenset({"matched"}), [], False),
    "raw-negative": (True, False, False, False, "--test262-files", frozenset({"matched"}), ["--test262-raw"], True),
    "raw-module-negative": (True, False, True, False, "--test262-modules", frozenset({"matched"}),
                            ["--test262-raw"], True),
}
REALM_API = {"createRealm", "global", "evalScript", "detachArrayBuffer"}
# Built-ins tagged with these features test Annex B properties that the draft requires of web
# browser hosts only (B.2). They run in the browser host.
ANNEX_B_BUILTINS = {"__proto__", "__getter__", "__setter__"}


def features(meta):
    field = re.search(rb"(?m)^features:[ \t]*\[([^\]]*)\]", meta)
    listed = re.search(rb"(?m)^features:[ \t]*\r?\n((?:[ \t]+-[ \t]*\S+[ \t]*(?:\r?\n|$))+)", meta)
    names = field[1].split(b",") if field else re.findall(rb"-[ \t]*(\S+)", listed[1]) if listed else []
    return {x.strip().decode() for x in names} - {""}


def front_matter(path):
    raw = path.read_bytes()
    meta = re.search(rb"/\*---(.*?)---\*/", raw, re.S)[1]
    field = re.search(rb"(?m)^flags: *\[([^\]]*)\]", meta)
    listed = re.search(rb"(?m)^flags: *\r?\n((?:[ \t]+- *[A-Za-z]+[ \t]*\r?\n?)+)", meta)
    names = field[1].split(b",") if field else re.findall(rb"- *([A-Za-z]+)", listed[1]) if listed else []
    flags = {x.strip().decode() for x in names} - {""}
    return raw, meta, flags


def uncovered_reason(path):
    """Describe why no profile selects a mode. This is a report, not a selection rule."""
    raw, meta, flags = front_matter(path)
    unusual = flags - {"generated", "module", "noStrict", "onlyStrict", "async", "raw",
                       "CanBlockIsTrue", "CanBlockIsFalse"}
    if unusual:
        return "flags:" + ",".join(sorted(unusual))
    if runtime.required_helpers(meta) is None:
        return "includes-format"
    apis = set(re.findall(rb"\$262\s*\.\s*([A-Za-z_$][\w$]*)", raw))
    other = sorted(a.decode() for a in apis if a.decode() not in REALM_API)
    if other:
        return "host-api:" + ",".join(other)
    if b"$DONE" in raw and "async" not in flags:
        return "done-without-async-flag"
    phase = re.search(rb"(?m)^ +phase: *(\w+)", meta)
    if phase:
        return "negative-" + phase[1].decode() + ("-async" if "async" in flags else "") + (
            "-realm" if apis else "")
    if apis and "async" in flags:
        return "realm-api-async"
    if apis and "module" in flags:
        return "realm-api-module"
    return "other"


def plan(suite, areas, runner, fuel, estimates, excluded_log):
    tasks, uncovered, profiles = [], [], {}
    harness = suite / "harness"
    for area in areas:
        directory = suite / "test" / area
        covered = set()
        for kind, (negative, asynchronous, module, realms, option, expected, options, raw) in KINDS.items():
            excluded = collections.Counter()
            for path, mode, helpers in runtime.selection(
                    directory, excluded, negative, asynchronous, module, runtime.ANY_HELPERS, realms=realms,
                    with_helpers=True, raw_only=raw, can_suspend="--test262-cannot-suspend" not in options,
                    html_dda="--test262-html-dda" in options):
                tags = features(front_matter(path)[1])
                if ("IsHTMLDDA" in tags) != ("--test262-html-dda" in options) and realms:
                    continue
                browser = area == "annexB" or (area == "built-ins" and bool(tags & ANNEX_B_BUILTINS))
                key = (area, kind, helpers, browser)
                if key not in profiles:
                    libraries = [] if raw else ["assert.js", "sta.js"] + (
                        ["doneprintHandle.js"] if asynchronous else [])
                    host = (["--test262-annex-b"] if browser else []) + options
                    command = [str(runner), *host, "--test262-fuel", str(fuel), option,
                               *(str(harness / name) for name in libraries + list(helpers))]
                    profiles[key] = pool.Profile(key, command, runtime.STATUSES, expected)
                covered.add((path, mode.split("/")[0]))
                tasks.append((profiles[key], path, mode,
                              estimates.get(pool.test_key(mode, path), pool.UNKNOWN_ESTIMATE)))
            excluded_log[area, kind] = excluded
        key = (area, "syntax-negative", (), area == "annexB")
        annex = ["--test262-annex-b"] if area == "annexB" else []
        profiles[key] = pool.Profile(key, [str(runner), *annex, "--syntax-files"], syntax.STATUSES,
                                     frozenset({"rejected"}), handshake=False)
        for path, mode in syntax.cases(directory, True):
            covered.add((path, mode))
            tasks.append((profiles[key], path, mode,
                          estimates.get(pool.test_key(mode, path), pool.UNKNOWN_ESTIMATE)))
        for path, mode in syntax.cases(directory, False):
            if (path, mode) not in covered:
                uncovered.append((area, mode, path, uncovered_reason(path)))
    return tasks, uncovered, profiles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path, help="complete Test262 checkout containing harness and test")
    parser.add_argument("--runner", type=Path, required=True, help="compiled ecma-run")
    parser.add_argument("--area", action="append", choices=AREAS, help="repeat to choose; default all present")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--fuel", type=int, default=100000)
    parser.add_argument("--timeout", type=int, default=120, help="seconds per mode")
    parser.add_argument("--setup-timeout", type=int, default=180, help="seconds per harness load")
    parser.add_argument("--memory-limit", type=float, default=2.0, metavar="GiB", help="per runner")
    parser.add_argument("--total-memory-limit", type=float, default=12.0, metavar="GiB", help="all runners")
    parser.add_argument("--order", type=Path, action="append", default=[], metavar="TSV",
                        help="earlier timings (mode, path, seconds columns); slow modes start first")
    parser.add_argument("--out", type=Path, required=True, metavar="TSV")
    parser.add_argument("--resume", action="store_true",
                        help="keep conclusive rows already in --out and run only the remaining modes")
    parser.add_argument("--retry", action="store_true",
                        help="with --resume, run only modes whose latest row is inconclusive")
    parser.add_argument("--only", type=Path, metavar="LIST",
                        help="run only the test files listed, one path relative to the suite per line")
    parser.add_argument("--list", action="store_true", help="print the plan summary only")
    args = parser.parse_args()
    if min(args.jobs, args.timeout, args.setup_timeout, args.fuel) < 1:
        parser.error("jobs, timeouts and fuel must be positive")
    if args.retry and not args.resume:
        parser.error("--retry requires --resume")
    runner = args.runner.resolve()
    areas = args.area or [a for a in AREAS if (args.suite / "test" / a).is_dir()]
    estimates = {}
    for path in args.order:
        for key, seconds in pool.read_estimates([path]).items():
            estimates[key] = max(estimates.get(key, 0.0), seconds)
    started = time.monotonic()
    excluded = {}
    tasks, uncovered, profiles = plan(args.suite, areas, runner, args.fuel, estimates, excluded)
    print(f"Planned {len(tasks)} modes in {len(profiles)} profiles, {len(uncovered)} modes without a profile, "
          f"in {time.monotonic() - started:.1f}s", file=sys.stderr, flush=True)

    uncovered_path = args.out.with_name(args.out.stem + "-uncovered.tsv")
    with uncovered_path.open("w", encoding="utf-8") as table:
        print("area", "mode", "path", "reason", sep="\t", file=table)
        for area, mode, path, reason in uncovered:
            print(area, mode, path.relative_to(args.suite), reason, sep="\t", file=table)

    def row_key(area, kind, includes, mode, path):
        return area, kind, includes, mode, path

    previous = {}
    if args.resume and args.out.exists():
        with args.out.open(encoding="utf-8") as table:
            next(table, None)
            for line in table:
                cells = line.rstrip("\n").split("\t")
                if len(cells) == 7:
                    previous[row_key(*cells[:5])] = cells[5]

    def describe(task):
        area, kind, helpers, _ = task[0].key
        return area, kind, ",".join(helpers), task[2], str(task[1].relative_to(args.suite))

    if args.only:
        wanted = {line.strip() for line in args.only.read_text().splitlines() if line.strip()}
        tasks = [t for t in tasks if str(t[1].relative_to(args.suite)) in wanted]
        print(f"Restricted to {len(tasks)} modes from {len(wanted)} listed files", file=sys.stderr, flush=True)
    if args.resume:
        if args.retry:
            tasks = [t for t in tasks if previous.get(row_key(*describe(t))) in pool.INCONCLUSIVE]
        else:
            tasks = [t for t in tasks if previous.get(row_key(*describe(t)), "timeout") in pool.INCONCLUSIVE]
        print(f"Resuming with {len(tasks)} modes", file=sys.stderr, flush=True)
    if args.list:
        counts = collections.Counter(t[0].key[:2] for t in tasks)
        for (area, kind), n in sorted(counts.items()):
            print(area, kind, n, sep="\t")
        reasons = collections.Counter(r for *_, r in uncovered)
        for reason, n in reasons.most_common():
            print("uncovered", reason, n, sep="\t")
        return 0

    counts = collections.Counter()
    done = 0
    with contextlib.ExitStack() as stack:
        exists = args.resume and args.out.exists()
        if exists and args.out.stat().st_size and not args.out.read_bytes().endswith(b"\n"):
            with args.out.open("a", encoding="utf-8") as table:
                print(file=table)  # A run stopped mid-row leaves a fragment that resume ignores.
        table = stack.enter_context(args.out.open("a" if exists else "w", encoding="utf-8"))
        if not exists:
            print("area", "kind", "includes", "mode", "path", "status", "seconds", sep="\t", file=table, flush=True)

        def report(task, status, seconds):
            nonlocal done
            print(*describe(task), status, f"{seconds:.6f}", sep="\t", file=table, flush=True)
            counts[task[0].key[0], task[0].key[1], status in task[0].expected] += 1
            done += 1
            if done % 1000 == 0 or done == len(tasks):
                print(f"{done}/{len(tasks)} after {time.monotonic() - started:.0f}s", file=sys.stderr, flush=True)

        pool.run(tasks, args.jobs, args.timeout, args.setup_timeout, report,
                 memory_limit=args.memory_limit * 2**30, total_memory_limit=args.total_memory_limit * 2**30,
                 log=lambda message: print(message, file=sys.stderr, flush=True))
    print(f"Finished in {time.monotonic() - started:.0f}s", file=sys.stderr)
    for (area, kind, expected), n in sorted(counts.items()):
        print(area, kind, "expected" if expected else "other", n, sep="\t", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
