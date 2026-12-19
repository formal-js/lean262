module

public import Ecma262.Grammar.Chart.Slash

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Combined.Substitution
open ASI LexicalAudit StableGoal Prefix.Levels
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {goal : NT} {args : List Argument}
    {before after : Stream} {first : Bool} {t : Token}
    {pending src chunk rest : Source}

/-- A syntactic fixed word can never spell a template continuation.
Check all generated alternatives, including opt-in grammar extensions. -/
private def fixed : Atom → Bool
  | .word w => (physical .template w).1 == 0
  | .opt a => fixed a
  | _ => true

private def verify (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => r.rhs.all fixed

private theorem checked (c : Config) : verify c = true := by
  rcases c with ⟨_|_,_,_|_,_,_,_⟩ <;> rfl

private theorem words (syn : syntactic nt = true) (mem : r ∈ productions c nt) :
    r.rhs.all fixed = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have rows := List.all_eq_true.mp (checked c) _ index
  have restore : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [restore] at rows
  exact List.all_eq_true.mp rows _ mem

private theorem reached (d : Reaches c t after env parent body before role gap kind)
    (syn : body.all syntaxAtoms = true) (ok : body.all fixed = true)
    (tag : (label .template t).1 = 1) :
    kind = some .TemplateMiddle ∨ kind = some .TemplateTail := by
  induction d with
  | word word =>
    have no := (Bool.and_eq_true_iff.mp ok).1
    unfold fixed at no
    change (physical .template (t.text.map Fin.val)).1 = 1 at tag
    rw [word] at tag
    rw [tag] at no
    contradiction
  | token lex =>
    obtain ⟨p⟩ := lex
    have eq := token (k := .template) (Bool.and_eq_true_iff.mp syn).1 p
    unfold label at tag
    rw [eq] at tag
    unfold Prefix.Levels.lexical at tag
    split at tag <;> first | contradiction | exact .inl rfl | exact .inr rfl
  | prior _ _ ih => exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp ok).2
  | take _ ih =>
    exact ih (by simpa [syntaxAtoms] using (Bool.and_eq_true_iff.mp syn).1)
      (by simpa [fixed] using (Bool.and_eq_true_iff.mp ok).1)
  | call mem _ _ _ ih =>
    have s := (Bool.and_eq_true_iff.mp syn).1
    exact ih (Bool.and_eq_true_iff.mp (syntax_rule s mem)).1 (words s mem)
  | restricted _ ih =>
    exact ih (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp syn).2).1)
      (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1)

theorem permitted (syn : syntactic goal = true)
    (d : Parse c goal args (before ++ t :: after))
    (tag : (label .template t).1 = 1) :
    permits c goal args before .TemplateMiddle ∨ permits c goal args before .TemplateTail := by
  obtain ⟨role,gap,k,hit⟩ := Operands.allowedOfParse syn d
  rcases reached hit (by simp [syntaxAtoms,syn]) (by rfl) tag with rfl|rfl
  · exact .inl ((permits_iff syn (.inr (.inl rfl)) after).mpr ⟨t,role,gap,hit⟩)
  · exact .inr ((permits_iff syn (.inr (.inr rfl)) after).mpr ⟨t,role,gap,hit⟩)

/-- The token stream is provisional. A complete derivation is required
to turn this structure into a verified contextual scan. -/
structure Plan (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (pending src : Source) where
  original : Stream
  tokens : Stream
  marks : List Bool
  aligned : Augmented original tokens marks
  valid : Parse c goal args (before ++ tokens) →
    ∃ gs, Lexed c goal args before first pending gs src original marks

abbrev First (c : Config) (goal : NT) (args : List Argument) (src : Source) :=
  Plan c goal args [] (goal == .Script || goal == .Module) [] src

def certified (s : First c goal args src) (d : Parse c goal args s.tokens) :
    FastContextual c goal args src :=
  ⟨s.original,s.tokens,s.marks,s.valid d,s.aligned⟩

private def eof (inserted : Bool) : Plan c goal args before first pending [] :=
  if inserted then ⟨[],[semi],[true],.eof,fun _ => ⟨[],.eof (.inr rfl)⟩⟩
  else ⟨[],[],[],.finish,fun _ => ⟨[],.eof (.inl rfl)⟩⟩

private def discard (old : Found c goal args before first src) (skip : trivia c src old.rest)
    (after : Plan c goal args before false (pending ++ old.chunk) old.rest) :
    Plan c goal args before first pending src :=
  ⟨after.original,after.tokens,after.marks,after.aligned,by
    intro d
    obtain ⟨_,_,ctx,step⟩ := old.valid
    obtain ⟨_,later⟩ := after.valid d
    exact ⟨_,.discard ctx step skip later⟩⟩

private def emit {inserted : Bool} (pending : Source)
    (next : StableGoal.Next c goal args before first pending src inserted)
    (after : Plan c goal args (before ++ emitTokens inserted (next.read.token pending))
      false [] next.read.rest) :
    Plan c goal args before first pending src :=
  let tok := next.read.token pending
  ⟨tok :: after.original,emitTokens inserted tok ++ after.tokens,emitMask inserted ++ after.marks,
    .emit inserted tok after.aligned,by
      intro d
      obtain ⟨_,_,ctx,step⟩ := next.read.valid
      obtain ⟨_,later⟩ := after.valid (by rw [List.append_assoc]; exact d)
      exact ⟨_,.emit ctx next.probe step next.keep later⟩⟩

private def continuation (syn : syntactic goal = true)
    (brace : src.head? = some 125)
    (step : Longest c (chooseGoal first false true) src chunk rest)
    (keep : ¬ trivia c src rest)
    (tag : (physical .template (chunk.map Fin.val)).1 = 1)
    (after : Plan c goal args (before ++ [⟨chunk,containsLT pending,pending⟩]) false [] rest) :
    Plan c goal args before first pending src :=
  let tok : Token := ⟨chunk,containsLT pending,pending⟩
  ⟨tok :: after.original,tok :: after.tokens,false :: after.marks,.emit false tok after.aligned,by
    intro d
    have possible := permitted (before := before) (t := tok) (after := after.tokens) syn d tag
    let choice := partialGoal (c := c) (goal := goal) (args := args) (before := before)
      (first := first) (src := src) false true
      (fun h => by rw [brace] at h; contradiction)
      (fun _ => ⟨fun _ => possible,fun _ => rfl⟩)
    obtain ⟨_,_,ctx,actual⟩ := choice.valid step
    obtain ⟨_,later⟩ := after.valid (by rw [List.append_assoc]; exact d)
    exact ⟨_,.emit (inserted := false) ctx (by intro eq; contradiction) actual keep later⟩⟩

/-- Match a right brace tentatively against the nearest unmatched
opening token. The stack is a hint only, used to avoid mistaking an
object literal or a block inside a substitution for its continuation. -/
private def pendingTemplate : Stream → Nat → Bool
  | [], _ => false
  | t :: ts, n =>
    let effect := (label .template t).2
    if effect == -1 || t.text == [125] then pendingTemplate ts (n+1)
    else if effect == 1 || t.text == [123] then
      if n == 0 then effect == 1 else pendingTemplate ts (n-1)
    else pendingTemplate ts n

/-- Rescan from the original source for each proposed ASI mask.
At a marked position use the usual original-token probe and rescan.
At an unmarked template continuation, defer the lexical goal check
to an actual parse of these tokens including the new semicolons. -/
def scan (c : Config) (goal : NT) (args : List Argument)
    (syn : syntactic goal = true) (fuel : Nat) (stops : List Nat)
    (index : Nat) (before : Stream) (first : Bool) (pending src : Source) :
    Option (Plan c goal args before first pending src) :=
  match src with
  | [] => some (eof (stops.contains index))
  | hd :: tl => do
    let ins := stops.contains index
    if brace : (hd :: tl).head? = some (125 : CodePoint) then
      if !ins && pendingTemplate before.reverse 0 then
        let .ok (.found chunk rest step (.isFalse keep)) :=
          fastLongest (lookup c fuel) (chooseGoal first false true) (hd :: tl) | none
        if tag : (physical .template (chunk.map Fin.val)).1 = 1 then
          let after ← scan c goal args syn fuel stops (index+1)
            (before ++ [⟨chunk,containsLT pending,pending⟩]) false [] rest
          return continuation syn brace step keep tag after
        else none
    let .ok (some old) := StableGoal.select (lookup c fuel)
      (selectContext c goal args syn fuel) before first (hd :: tl) | none
    match old.skip with
    | .isTrue skip =>
      let after ← scan c goal args syn fuel stops index before false (pending ++ old.chunk) old.rest
      return discard old skip after
    | .isFalse keep =>
      let .ok (some next) := StableGoal.choose (lookup c fuel)
        (selectContext c goal args syn fuel) (rejectOracle syn (tests c goal args fuel))
        pending old keep ins | none
      let after ← scan c goal args syn fuel stops (index+1)
        (before ++ emitTokens ins (next.read.token pending)) false [] next.read.rest
      return emit pending next after
termination_by src.length
decreasing_by
  all_goals first | exact old.progress | exact next.read.progress | exact ContextSearch.progress step

private def hasOpen : Source → Bool
  | [] => false
  | p :: ps => (p == 36 && ps.head? == some 123) || hasOpen ps

def possible (src : Source) : Bool := src.contains 96 && src.contains 125 && hasOpen src

end Ecma262.Grammar.Chart.Combined.Substitution
