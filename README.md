# lean262

lean262 is an experimental, executable full formalization of the latest JavaScript specification
([ECMA-262](https://github.com/tc39/ecma262/blob/448ad87fe4ba07287d18e56065ba27408385ed35/spec.html)) in Lean 4.

> [!WARNING]
> lean262 is highly experimental. The code is written by AI and only partially reviewed due to its
> scale. It is thoroughly tested by both Test262 and custom checks. Please file issues if you find
> anything!

- Every clause of the draft that has an algorithm or grammar is linked to its Lean definition in
  [`clauses.tsv`](clauses.tsv).
- On the draft's Test262 tests, 98.1% of files pass and 99.9% of conclusive runs. The failures are
  places where Test262 and the draft's text disagree; lean262 follows the text.
- Proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
  [`tools/Audit.lean`](tools/Audit.lean) checks every declaration.
- Intl (ECMA-402) and proposals outside the draft are not included.

## Run JavaScript

```sh
lake build ecma-run
.lake/build/bin/ecma-run --script '[1, 2, 3].map(x => x * 2)'                         # [2,4,6]
.lake/build/bin/ecma-run --module 'import {x} from "a"; export const y = x + 2;' \
  a 'export const x = 40;'                                                              # {"y":42}
```

Each result comes with a proof that the semantics' `Runs` relation produces it. Execution that
exceeds the search budget is reported as inconclusive, never as a result.

## Use it from Lean

lean262 uses Lean's module system: importers load definitions and theorem statements, not proof
bodies.

```lean
import Ecma262.Semantics   -- grammar, parser, lowering, `Runs`, realms, intrinsics, runner
```

Function bodies lower to a data IR (`Ecma262.Runtime.IR`). `compileFunction` is defined as the
denotation of `compileFunctionData`, so you can inspect or compare lowered code as plain data.

## Build and check

Requires [elan](https://github.com/leanprover/elan) (the toolchain is pinned in `lean-toolchain`)
and Python 3.

```sh
lake build              # the library and regression theorems
./tools/check.sh        # fetch and hash-check inputs, generated files, build, axiom audit
./tools/check.sh --compare   # also compares numeric and string results with Node
```

## Layout

| path | contents |
|---|---|
| `Ecma262/Grammar` | lexical and syntactic grammar, chart parser, early errors |
| `Ecma262/Runtime` | runtime semantics, built-ins, realms, jobs, modules, the runner |
| `Ecma262/RegExp` | regular expression syntax and matching |
| `Ecma262/ValueDomain`, `Ecma262/Number*` | Numbers, BigInts, Strings, real arithmetic |
| `Checks` | regression theorems |
| `tools` | generators, audit, runner, Test262 drivers |
| `spec` | the pinned revision and checksums; `tools/fetch_spec.sh` downloads the draft and Unicode data |

## License

lean262 is licensed under [Apache-2.0](LICENSE). The fetched draft and HTML tables are under the
[TC39 licence](spec/LICENSE.md), and the Unicode data files under the
[Unicode licence](spec/UNICODE-LICENSE.txt).

## Disclaimer

lean262 is an independent project. It is not affiliated with or endorsed by Ecma International or
TC39, and it is not an official reference implementation of ECMA-262.
