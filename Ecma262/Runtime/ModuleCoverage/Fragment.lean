module

public import Ecma262.Runtime.ModuleCoverage.Flow
public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions
public import Ecma262.Runtime.ModuleCoverage.Mixed
public import Ecma262.Runtime.ModuleCoverage.While
public import Ecma262.Runtime.ModuleCoverage.For
public import Ecma262.Runtime.ModuleCoverage.Switch
public import Ecma262.Runtime.ModuleCoverage.Try
public import Ecma262.Runtime.ModuleCoverage.Functions.Directive
public import Ecma262.Runtime.ModuleCoverage.Blocks
public import Ecma262.Runtime.ModuleCoverage.Branches
public import Ecma262.Runtime.ModuleCoverage.Functions
public import Ecma262.Runtime.ModuleCoverage.Classes
public import Ecma262.Runtime.ModuleCoverage.Bindings.Wrappers
public import Ecma262.Runtime.SourceTest

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Fragment
open Grammar SourceCode ExportAudit Conformance SourceDecision

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : ScriptSyntax.Options} {n : Node} {src : Source} {p : Profile}
    {h : Heap} {id : ModuleId} {budget : Nat}

def nonStatement : Node → Bool
  | .production .ExportDeclaration _ _
      [.terminal _,.terminal _,.production .AssignmentExpression ..,.terminal _] => true
  | other => header other

theorem nonStatement_ready {xs : List Article} {a : Article} {i : Nat}
    (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n xs) (member : (a,i) ∈ xs.zipIdx)
    (supply : Operands.Supply r opts n) (pass : nonStatement a.node = true) :
    Ready r opts i a := by
  obtain ⟨⟨_,item⟩,_⟩ := Expressions.at_item doc member
  cases item with
  | imported => trivial
  | ordinary => contradiction
  | exported decl =>
    cases decl with
    | fromModule | withAttributes | localList => trivial
    | direct kind | defaultDeclaration kind => rcases kind with rfl|rfl <;> contradiction
    | defaultExpression =>
      obtain ⟨_,found⟩ := Expressions.at_default doc member
      have typed := (supply _ ⟨_,found⟩).get (by decide) (Expressions.input ok found)
      obtain ⟨e,code,_⟩ := Expressions.translated ok found typed [i]
      exact ⟨e,code⟩

def item (x : Node) := nonStatement x || Simple.includes (fun _ => true) x ||
  Bindings.supported x || Functions.Directive.supported x || Classes.supported x || Branches.supported x ||
  Blocks.includes (fun _ => true) x || While.supported x || For.supported x ||
  Switch.supported x || Try.supported x || Mixed.supported x || Mixed.Exceptions.supported x ||
  Mixed.Exceptions.Clauses.supported x || Flow.supported x

def covers (n : Node) := Operands.covers n && (ModuleBody.items n).all item

theorem support (ok : Accepted .module (sourceFeatures r opts) src n)
    (test : covers n = true) : localSupport r opts n := by
  obtain ⟨cover,items⟩ := Bool.and_eq_true_iff.mp test
  have supply := Operands.supply ok cover
  intro xs doc a i member
  have mem : a ∈ xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  have pass : item a.node = true :=
    List.all_eq_true.mp items _ (doc.items.symm ▸ List.mem_map_of_mem mem)
  simp only [item,Bool.or_eq_true_iff] at pass
  rcases pass with (((((((((((((header|stmt)|decl)|fn)|cls)|branch)|block)|loop)|forLoop)|switch)|attempt)|mixed)|extra)|clauses)|flow
  · exact nonStatement_ready ok doc member supply header
  · exact Simple.ready_with ok doc member supply stmt
  · exact Bindings.ready ok doc member supply decl
  · exact Functions.Directive.ready ok doc member supply fn
  · exact Classes.ready ok doc member cover cls
  · exact Branches.ready ok doc member supply branch
  · exact Blocks.ready_with ok doc member supply block
  · exact While.ready ok doc member supply loop
  · exact For.ready ok doc member supply forLoop
  · exact Switch.ready ok doc member supply switch
  · exact Try.ready ok doc member supply attempt
  · exact Mixed.ready ok doc member supply mixed
  · exact Mixed.Exceptions.ready ok doc member supply extra
  · exact Mixed.Exceptions.Clauses.ready ok doc member supply clauses
  · exact Flow.ready ok doc member supply flow

theorem translated (ok : Accepted .module (sourceFeatures r opts) src n)
    (test : covers n = true) : ∃ code, ModuleBody.compile r n opts = .ok code :=
  translation ok (support ok test)

def checkSource (f : Features) (src : Source) (budget := 200000) :=
  SourceTest.checkTree .module covers f src budget

theorem decision (test : checkSource p.features src budget = some true) :
    ∃ n, Accepted .module p.features src n ∧ WellTranslated .module p.features src (modules p) :=
  SourceTest.decision (test := covers) (fun ok h => translated ok h) test

theorem no_gap (test : checkSource p.features src budget = some true)
    (answer : SourceDecision.Result .module p.features src (modules p)) :
    SourceCoverage.gap answer = false := by
  obtain ⟨_,_,h⟩ := decision (p := p) test
  exact (SourceCoverage.gap_free answer).mpr h

/-- Installation includes the request and binding tables used by
resolution. Resolving requests, linking and evaluation are separate. -/
theorem installs (test : checkSource p.features src budget = some true)
    (free : h.modules id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ n code final, Accepted .module p.features src n ∧ covers n = true ∧
      Expressions.Stored δ p.realm p.opts src n h final id host code := by
  obtain ⟨n,ok,pass⟩ := SourceTest.check_some.mp test
  obtain ⟨xs,doc⟩ := module_text ok.parsed
  obtain ⟨bs,code,good⟩ := ordered (support ok pass _ doc)
  obtain ⟨_,final,saved⟩ := Expressions.install ok doc code good free δ host
  exact ⟨n,_,final,ok,pass,saved⟩

end Ecma262.Runtime.ModuleCoverage.Fragment
