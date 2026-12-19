module

-- Grammar, parse trees and derivations, and the verified parser.
public import Ecma262.Grammar.Tree
public import Ecma262.Grammar.Chart.Total
-- Translation of Scripts, Modules and function bodies. Expressions (`IR.Code`) and
-- statements (`IR.Stmt`) lower to a data IR whose `denote` is the executed program;
-- `compileFunction` is the denotation of the data lowering `compileFunctionData`.
public import Ecma262.Runtime.IR
public import Ecma262.Runtime.IR.Statement
public import Ecma262.Runtime.Syntax
public import Ecma262.Runtime.Script
public import Ecma262.Runtime.FunctionExecution
-- Printing lowered IR as Lean terms, and lowering function declarations from source text.
public import Ecma262.Runtime.IR.Export
-- Programs, `Runs`, realm creation and the intrinsics.
public import Ecma262.Runtime.Core
public import Ecma262.Runtime.Intrinsics
public import Ecma262.Runtime.RealmLayout
-- The runner. `Runner.source_sound`, `Runner.script_sound`, `Runner.exists_of_success`,
-- `Runner.Drained.ends` and `Runner.Modules.Trace.reached` relate its answers to `Runs`.
public import Ecma262.Runtime.Runner.Realm
public import Ecma262.Runtime.Runner.Script
public import Ecma262.Runtime.Runner.Jobs
public import Ecma262.Runtime.Runner.Modules
public import Ecma262.Runtime.Runner.Frontend

/-!
# The ECMAScript semantics

This is the entry point for verifiers that state and prove theorems about
programs. It contains the grammar and the verified parser with its parse and
derivation types, the translation of parse trees into programs, the `Program`
and `Runs` semantics with realm creation and the intrinsics, and the runner
together with the theorems that relate its answers to `Runs`. It does not
contain audits of individual clauses, examples, regression proofs or the
Test262 harness; `import Ecma262` provides those as well.
-/
