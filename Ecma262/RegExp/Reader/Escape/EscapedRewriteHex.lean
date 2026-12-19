module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteSuffix

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {ts rest part : Grammar.Stream} {nt : NT} {ρ : Env} {args : List Argument}
    {c : Config} {body : List Atom} {r : Rule}

/-- The grammar under a RegExpUnicodeEscapeSequence candidate only
calls these nonterminals. They have neither lookahead nor priority. -/
def digits : NT → Bool
  | .HexLeadSurrogate | .HexTrailSurrogate | .HexNonSurrogate | .Hex4Digits
  | .HexDigit | .HexDigits | .NumericLiteralSeparator | .CodePoint => true
  | _ => false

def simple : Atom → Bool
  | .chars text => !(text.contains 92)
  | .call n _ => digits n
  | _ => false

def unguarded : Atom → Bool
  | .chars _ => true
  | .call n _ => digits n
  | _ => false

theorem subrules (digit : digits nt = true) (mem : r ∈ productions c nt) :
    r.rhs.all simple = true ∧ r.rhs.all unguarded = true := by
  have ok : (productions c nt).all (fun r => r.rhs.all simple && r.rhs.all unguarded) = true := by
    unfold digits at digit
    split at digit <;> first | rfl | contradiction
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r mem)

theorem no_slash (d : Chart.D c ρ body ts rest) (ok : body.all simple = true) :
    92 ∉ spelling (d.forest.flatMap Node.span) := by
  induction d with
  | done => simp [Derivation.forest,spelling]
  | chars h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have first := ok.1
    simp [simple] at first
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    exact fun m => (List.mem_append.mp m).elim
      (fun a => first (((Notation.spelling_input _).trans h) ▸ (show 92 ∈ spelling _ from a))) (ih ok.2)
  | call mem _ d _ _ left right =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have head := left (subrules ok.1 mem).1
    rw [List.append_cancel_right d.forest_span] at head
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    exact fun m => (List.mem_append.mp m).elim head (right ok.2)
  | _ => rw [List.all_cons,Bool.and_eq_true] at ok; have bad := ok.1; contradiction

private def width : Atom → Nat
  | .chars text => text.length
  | .call .HexDigit _ => 1
  | .call .Hex4Digits _ | .call .HexTrailSurrogate _ => 4
  | _ => 0

private def fixed : Atom → Bool
  | .chars _ | .call .HexDigit _ | .call .Hex4Digits _ | .call .HexTrailSurrogate _ => true
  | _ => false

private theorem measure (d : Chart.D c ρ body ts rest) (ok : body.all fixed = true) :
    (d.forest.flatMap Node.span).length = (body.map width).sum := by
  induction d with
  | done => rfl
  | chars h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [Derivation.forest,List.flatMap_cons,Node.span,List.length_append,ih ok.2,
      List.map_cons,List.sum_cons,← h];simp [width,input]
  | @call nt r _ args _ _ _ _ mem _ d _ _ left right =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have scope : (productions c nt).all (fun q => q.rhs.all fixed &&
        (q.rhs.map width).sum == width (.call nt args)) = true := by
      have item := ok.1
      have alt : nt = .HexDigit ∨ nt = .Hex4Digits ∨ nt = .HexTrailSurrogate := by
        unfold fixed at item; split at item <;> first | contradiction | (rename_i e;cases e;simp)
      rcases alt with rfl|rfl|rfl <;> rfl
    obtain ⟨inner,amount⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp scope _ mem)
    have length := (left inner).trans (eq_of_beq amount)
    rw [List.append_cancel_right d.forest_span] at length
    rw [Derivation.forest,List.flatMap_cons,Node.span,List.length_append,right ok.2,length,
      List.map_cons,List.sum_cons]
  | _ => rw [List.all_cons,Bool.and_eq_true] at ok; have bad := ok.1; contradiction

theorem trail (d : Chart.D c ρ [.call .HexTrailSurrogate []] ts rest) :
    (d.forest.flatMap Node.span).length = 4 ∧
    Condition.holds c (spelling (d.forest.flatMap Node.span)) .trail = true ∧
    Opaque (d.forest.flatMap Node.span) := by
  refine ⟨measure d rfl,?_,plain (no_slash d rfl)⟩
  cases d with
  | call mem _ _ check next =>
    cases next
    change _ ∈ rulesHexTrailSurrogate at mem
    cases List.mem_singleton.mp mem
    simp only [Derivation.forest,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
    exact check


private theorem trailGuard {word : Grammar.Stream}
    (len : word.length = 4) (ok : Condition.holds c (spelling word) .trail = true)
    (bounded : Opaque word) :
    Opaque (input [92,117] ++ word) := by
  intro p h pre rest tail eq
  cases pre with
  | nil =>
    exfalso
    have take : word = (word ++ rest).take 4 := by rw [← len,List.take_left]
    change ⟨[92],false,[]⟩ :: ⟨[117],false,[]⟩ :: (word ++ rest) =
      input (chunk p) ++ tail at eq
    rcases triggered h with rfl|rfl|rfl|rfl|rfl
    · exact (show (117 : CodePoint) ≠ 47 by decide) (List.cons.inj (congrArg Token.text (List.cons.inj (List.cons.inj eq).2).1)).1
    · exact (show (117 : CodePoint) ≠ 110 by decide) (List.cons.inj (congrArg Token.text (List.cons.inj (List.cons.inj eq).2).1)).1
    · exact (show (117 : CodePoint) ≠ 114 by decide) (List.cons.inj (congrArg Token.text (List.cons.inj (List.cons.inj eq).2).1)).1
    · change _ = ⟨[92],false,[]⟩ :: ⟨[117],false,[]⟩ :: (input [50,48,50,56] ++ tail) at eq
      rw [(List.cons.inj (List.cons.inj eq).2).2] at take
      rw [take] at ok
      contradiction
    · change _ = ⟨[92],false,[]⟩ :: ⟨[117],false,[]⟩ :: (input [50,48,50,57] ++ tail) at eq
      rw [(List.cons.inj (List.cons.inj eq).2).2] at take
      rw [take] at ok
      contradiction
  | cons t more =>
    have inner : Opaque (input [117] ++ word) := Opaque.join (plain (by decide)) bounded
    have stop := inner h more rest tail (List.cons.inj eq).2
    exact Nat.succ_le_succ stop

private theorem connector (d : Chart.D c ρ [.chars [92,117],.call .HexTrailSurrogate []] ts rest) :
    Opaque (d.forest.flatMap Node.span) := by
  cases d with
  | @chars _ _ _ _ _ ps h next =>
    have eq : ps = [92,117] := by
      rcases ps with _|⟨a,_|⟨b,_|⟨u,v⟩⟩⟩ <;> simp at h
      obtain ⟨one,two⟩ := h
      rw [show a = 92 from Fin.ext one,show b = 117 from Fin.ext two]
    subst ps
    obtain ⟨n,ok,head⟩ := trail next
    intro p; exact trailGuard n ok head (p := p)

theorem opacity (mem : r ∈ productions c .RegExpUnicodeEscapeSequence)
    (d : Chart.D c ρ r.rhs ts rest) : Opaque (d.forest.flatMap Node.span) := by
  change r ∈ rulesRegExpUnicodeEscapeSequence at mem
  simp only [rulesRegExpUnicodeEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> try exact plain (no_slash d rfl)
  cases d with
  | chars h next =>
    rw [Derivation.forest,List.flatMap_cons,Node.span]
    apply Opaque.join (plain (by rw [Notation.spelling_input,h];decide))
    cases next with
    | call mem _ sub _ more =>
      rw [Derivation.forest,List.flatMap_cons,Node.span]
      have absent := no_slash sub (subrules rfl mem).1
      rw [List.append_cancel_right sub.forest_span] at absent
      intro p; exact Opaque.join (plain absent) (connector more) (p := p)

end Ecma262.RegExp.Reader.EscapedRewrite
