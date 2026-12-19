module

public import Ecma262.Runtime.LabelAudit.Compiler
public import Ecma262.Runtime.LabelAudit.Long

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LabelAudit
open Grammar ScriptSyntax LoopAudit ReferenceRecords

variable {k : Kind} {tree idNode body : Node} {r : Realm} {opts : Options} {cfg : Config}
    {tail : Bool} {path : List Nat} {answer : Syntax.Translation ScriptBody}
    {δ : Dispatch} {h final : Heap} {out : Outcome Completion}

/-- Execute a directly nested breakable or labelled statement with the
given label set. A statement without such a method, including a function
declaration, uses ordinary Evaluation. -/
def evaluate (s : ScriptBody) (r : Realm) : Labelled := (s.labelledRun.getD (.plain s.code)).denote r

/-- A bare break remains bare at a label. It can only be consumed by a
BreakableStatement, which performs its own completion-value handling. -/
def absorb (names : List JSString) : Completion → Completion
  | .breakLoop v (some target) =>
    if target ∈ names then .normal v else .breakLoop v (some target)
  | c => c

theorem absorb_cons (name : JSString) (names : List JSString) (c : Completion) :
    takeLabel name (absorb names c) = absorb (name::names) c := by
  rcases c with _|_|_|⟨_,_|target⟩|_ <;> try rfl
  by_cases mem : target ∈ names <;> simp [absorb,takeLabel,mem]

theorem absorb_nil (c : Completion) : absorb [] c = c := by
  rcases c with _|_|_|⟨_,_|_⟩|_ <;> rfl

theorem one (name : JSString) (s : ScriptBody) (prior : List JSString) :
    Runs δ h (evaluate (s.withLabel name) r prior) final out ↔
      ∃ raw, Runs δ h (evaluate s r (prior ++ [name])) final raw ∧
        out = raw.map (takeLabel name) := by
  change run δ (labelled name (evaluate s r) prior) _ _ _ ↔ _
  rw [run_label]
  constructor
  · rintro (⟨_,_,ran,rfl,rfl⟩|⟨_,err,rfl⟩)
    · exact ⟨_,ran,rfl⟩
    · exact ⟨_,err,rfl⟩
  · rintro ⟨(_|_),step,rfl⟩
    · exact .inr ⟨_,step,rfl⟩
    · exact .inl ⟨_,_,step,rfl,rfl⟩

/-- Outermost labels are passed first. Only a labelled break that
targets this chain becomes normal. The value, including empty, is
preserved and the heap at the end of the child is the final heap. -/
theorem chain (names prior : List JSString) (s : ScriptBody) :
    Runs δ h (evaluate (wrapLabels names s) r prior) final out ↔
      ∃ raw, Runs δ h (evaluate s r (prior ++ names)) final raw ∧
        out = raw.map (absorb names) := by
  induction names generalizing prior out with
  | nil =>
    rw [List.append_nil]
    constructor
    · exact fun proof => ⟨out,proof,by cases out <;> simp [Except.map,absorb_nil]⟩
    · rintro ⟨(_|_),step,rfl⟩ <;> simpa only [Except.map,absorb_nil,wrapLabels,List.foldr_nil] using step
  | cons name names ih =>
    change Runs δ h (evaluate ((wrapLabels names s).withLabel name) r prior) final out ↔ _
    rw [one]
    constructor
    · rintro ⟨_,ran,rfl⟩
      obtain ⟨raw,step,rfl⟩ := (ih (prior ++ [name])).mp ran
      rw [List.append_assoc,List.singleton_append] at step
      exact ⟨raw,step,by cases raw <;> simp [Except.map,absorb_cons]⟩
    · rintro ⟨raw,step,rfl⟩
      refine ⟨raw.map (absorb names),(ih _).mpr ⟨raw,?_,rfl⟩,?_⟩
      · simpa only [List.append_assoc,List.singleton_append]
      · cases raw <;> simp [Except.map,absorb_cons]

/-- Compiler execution in a nonempty enclosing label set and ordinary
Evaluation with the empty set are both covered, with the same test for
label matching. -/
def Meaning (δ : Dispatch) (r : Realm) (cfg : Config) (k : Kind) (idNode : Node)
    (answer : Syntax.Translation ScriptBody) (prior : List JSString) : Effect Completion :=
  fun h final out => ∃ name s raw, decode cfg idNode = .ok name ∧ k.allowed (effective r cfg) = true ∧
    answer = .ok s ∧ Runs δ h (evaluate s r (prior ++ [name])) final raw ∧
    out = raw.map (takeLabel name)

private theorem execute (prior : List JSString) :
    (∃ compiled, (assemble r cfg k idNode answer).map Piece.body = .ok (.body compiled) ∧
      Runs δ h (evaluate compiled r prior) final out) ↔
      Meaning δ r cfg k idNode answer prior h final out := by
  unfold Meaning assemble checkItem
  cases decode cfg idNode with
  | error => simp [Except.map]
  | ok name =>
    cases legal : k.allowed (effective r cfg) with
    | false => simp [Except.map]
    | true =>
      cases answer with
      | error => simp [Except.map]
      | ok s =>
        simp [Except.map]
        cases k <;> exact one name s prior

theorem Layout.labelled (layout : Layout k tree idNode body)
    (child : Child r opts cfg path tail body answer) (prior : List JSString) :
    (∃ compiled, LoopAudit.compile r opts tree path cfg tail = .ok (.body compiled) ∧
        Runs δ h (evaluate compiled r prior) final out) ↔
      Meaning δ r cfg k idNode answer prior h final out := by
  rw [layout.compile child]
  exact execute _

theorem Layout.execution (layout : Layout k tree idNode body)
    (ready : runtimeCoversReady tree = true) (child : Child r opts cfg path false body answer) :
    (∃ compiled, translateBody r cfg opts tree path = .ok (.body compiled) ∧
        Runs δ h (compiled.run r) final out) ↔
      Meaning δ r cfg k idNode answer [] h final out := by
  rw [layout.translate ready child,← execute]
  unfold assemble
  cases decode cfg idNode with
  | error => simp [Except.map]
  | ok name =>
    cases checkItem (effective r cfg) k answer with
    | error => simp [Except.map]
    | ok s =>
      simp [Except.map]
      rfl

theorem source (d : ASI.RefinedText parser .LabelledStatement params text tree) :
    ∃ k idNode body, Layout k tree idNode body ∧ ∀ r opts cfg path answer,
      Child r opts cfg path false body answer →
      translateBody r cfg opts tree path = (assemble r cfg k idNode answer).map Piece.body ∧
      ∀ δ h final out, (∃ compiled, translateBody r cfg opts tree path = .ok (.body compiled) ∧
        Runs δ h (compiled.run r) final out) ↔
        Meaning δ r cfg k idNode answer [] h final out := by
  obtain ⟨k,idNode,body,layout⟩ := fromText d
  exact ⟨k,idNode,body,layout,fun _ _ _ _ _ child =>
    ⟨layout.translate d.ready child,fun _ _ _ _ => layout.execution d.ready child⟩⟩

end Ecma262.Runtime.LabelAudit
