module

public import Ecma262.RegExp.Reader.Escape.Mixed.Short

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed.Compact
open Grammar
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def expanded (n : Nat) := sequence (8232 :: List.replicate n 8233)

theorem expanded_succ (n : Nat) : expanded (n+1) =
    .sequence (expanded n) (.literal (some 8233)) := by
  unfold expanded
  rw [List.replicate_succ']
  exact sequence_snoc (8232 :: List.replicate n 8233) 8233

variable {m : Mode}

noncomputable def effect (rec : Record m) (n : Nat) : Matcher m .forward :=
  thenMatch (literalMatcher rec (Runs.point m 8232))
    (Runs.power (literalMatcher rec (Runs.point m 8233)) n)

theorem expanded_denotes (rec : Record m) (n : Nat) :
    (expanded n).denote rec .forward = some (effect rec n) := by
  induction n with
  | zero => exact Runs.sound 8232 rec .forward (expanded 0) (n := 1) rfl
  | succ n ih =>
    have one := Runs.sound 8233 rec .forward (.literal (some 8233)) (n := 1) rfl
    rw [expanded_succ,Shape.denote,ih,one]
    exact congrArg (fun (right : Matcher m .forward) =>
      some (thenMatch (literalMatcher rec (Runs.point m 8232)) right))
      (Runs.power_add _ n 1)

theorem compact_denotes (rec : Record m) (n : Nat) :
    (compactShape n).denote rec .forward = some (effect rec n) := by
  have left := Runs.sound 8232 rec .forward (.sequence .empty (.literal (some 8232))) (n := 1) rfl
  have right := Runs.sound 8233 rec .forward
    (.quantified (.literal (some 8233)) (some 0) (some ⟨n,some n,true⟩) 0) (n := n)
    (by simp [Runs.count];rfl)
  rw [compactShape,Shape.denote,left,right]
  rfl

theorem agree {node : Node} {n : Nat} {s : Shape} (rec : Record m)
    (actual : shape false node = some s)
    (denotation : s.denote rec .forward = some (effect rec n)) :
    compile node false rec = some (compilePattern rec (effect rec n)) := by
  obtain ⟨x,_,ex⟩ := Option.map_eq_some_iff.mp actual
  rw [compile,compileSubpattern,x.property,ex,denotation]
  rfl

def source (n : Nat) (h : n+2 < 2^53) : JSString :=
  ⟨separators n,by rw [separator_length];exact h⟩

abbrev slot (n : Nat) (h : n+2 < 2^53) (node : Node) : Slots :=
  ⟨source n h,JSString.empty,node,false⟩

theorem input_shape (n : Nat) (h : n+2 < 2^53) {node : Node}
    (valid : Ready (slot n h node)) :
    shape false node = some (expanded (n+1)) ∧ Mixed.Clean k node := by
  have rep := represented contextFlags (separator_input n).1 valid.parsed
  have ps : points (source n h) JSString.empty = 8232 :: List.replicate (n+1) 8233 := by
    change (separators n).map UTF16.single = _
    rw [separators,List.map_cons,List.map_cons,List.map_replicate,List.replicate_succ]
    rfl
  change Represents k node (sequence (points (source n h) JSString.empty)) at rep
  rw [ps] at rep
  exact ⟨rep.shape_eq,rep.toClean⟩

/-- A valid display of at most 30 UTF-16 units for each mixed separator
source, independently of which successful parse was used. The exact count
describes the trailing paragraph separators only. -/
theorem permitted (n : Nat) (h : n+2 < 2^53) {node : Node}
    (valid : Ready (slot n h node)) :
    EscapePattern (slot n h node) (output (n+1) (by omega)) := by
  have small : n+1 < 2^53 := by omega
  obtain ⟨input,clean⟩ := input_shape n h valid
  obtain ⟨other,read,otherClean,result⟩ := parse (n+1)
  refine ⟨valid.flags,valid.parsed,printable _ small,other,?_,?_,[],names clean,names otherClean⟩
  · change PatternGrammar.success false ((output (n+1) small).val.map UTF16.single) false false other
    rw [points_eq];exact read
  · let recd := (slot n h node).record
    have count := clean.counted.trans otherClean.counted.symm
    refine ⟨compilePattern recd (effect recd (n+1)),agree _ input (expanded_denotes _ _),?_⟩
    rw [← sameRecord (slot n h node) other count]
    exact agree recd result (compact_denotes _ _)

/-- A shortest failure within the admitted fragment really has a valid
draft spelling. The reader's current list of candidates misses it. -/
theorem missed (readBudget displayBudget : Nat) :
    ∃ slots out, slots.source.val.length = (2^53 + 5) / 6 ∧
      (totalParsePattern false slots.source JSString.empty readBudget).val = some slots.pattern ∧
      Ready slots ∧ (displayPattern slots displayBudget).isSome = false ∧
      EscapePattern slots out ∧ out.val.length ≤ 30 := by
  suffices witness : ∀ n, n + 2 = (2^53 + 5) / 6 →
      ∃ slots out, slots.source.val.length = (2^53 + 5) / 6 ∧
        (totalParsePattern false slots.source JSString.empty readBudget).val = some slots.pattern ∧
        Ready slots ∧ (displayPattern slots displayBudget).isSome = false ∧
        EscapePattern slots out ∧ out.val.length ≤ 30 from
    witness ((2^53 + 5) / 6 - 2) (by decide)
  intro n eq
  have h : n+2 < 2^53 := by omega
  obtain ⟨ok,mixed⟩ := separator_input n
  obtain ⟨tree,read,valid,test⟩ := read_display (s := source n h) contextFlags ok mixed readBudget displayBudget
  refine ⟨slot n h tree,output (n+1) (by omega),(separator_length n).trans eq,read,valid,
    ?_,permitted n h valid,units_length _ (by omega)⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  have size := test.mp yes
  change ((separators n).flatMap emit).length < 2^53 at size
  rw [separator_expansion] at size
  omega

end Ecma262.RegExp.Reader.Respell.Mixed.Compact
