module

public import Ecma262.RegExp.Reader.Escape.UnicodeDisplayLexical

@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeDisplay
open Grammar Respell
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Literal

/-- A forward simulation of the lexical grammar. Entry states not used
by a production in a literal are left unspecified. -/
def edge : NT → State → Option State
  | .RegularExpressionBody,.first | .RegularExpressionFirstChar,.first
  | .RegularExpressionChars,.outside | .RegularExpressionChar,.outside
  | .RegularExpressionClass,.first | .RegularExpressionClass,.outside
  | .RegularExpressionBackslashSequence,.first | .RegularExpressionBackslashSequence,.outside
  | .RegularExpressionNonTerminator,.escaped => some .outside
  | .RegularExpressionClassChars,.inside | .RegularExpressionClassChar,.inside
  | .RegularExpressionBackslashSequence,.inside | .RegularExpressionNonTerminator,.classEscaped => some .inside
  | _,_ => none

def steps : List Atom → State → Option State
  | [],s => some s
  | .call nt _ :: rest,s => (edge nt s).bind (steps rest)
  | .chars text :: rest,s => if good s text then steps rest (walk s text) else none
  | _,_ => none

def specialCase (nt : NT) (r : Rule) : Bool :=
  match nt,r.check with
  | .RegularExpressionNonTerminator,.exclude _ | .RegularExpressionFirstChar,.exclude _
  | .RegularExpressionChar,.exclude _ | .RegularExpressionClassChar,.exclude _ => true
  | _,_ => false

theorem table (nt : NT) :
    (productions {} nt).all (fun r => specialCase nt r ||
      states.all fun s => (edge nt s).isNone || steps r.rhs s == edge nt s) = true := by
  cases nt <;> rfl

variable {ts rest part : Grammar.Stream} {ρ : Env} {r : Rule} {nt : NT} {s t : State}

theorem single (mem : r ∈ productions {} .RegularExpressionNonTerminator)
    (d : Chart.D {} ρ r.rhs (part ++ rest) rest)
    (check : r.check.holds {} (Grammar.spelling part) = true) :
    ∃ p, Grammar.spelling part = [p] ∧ p ∉ [10,13,8232,8233] := by
  change r ∈ rulesRegularExpressionNonTerminator at mem
  cases List.mem_singleton.mp mem
  obtain ⟨r,s,mem,eq,_,⟨sub⟩,_⟩ := Notation.alternative_iff.mp
    (show Derives {} ρ [.call .SourceCharacter []] (part ++ rest) rest from ⟨d⟩)
  change r ∈ rulesSourceCharacter at mem
  cases List.mem_singleton.mp mem
  obtain ⟨p,tree⟩ := Mixed.Inverse.source sub
  have span := List.append_cancel_right sub.forest_span
  rw [tree,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at span
  subst part
  exact ⟨p.val,rfl,by simpa [Condition.holds,Grammar.spelling,input] using check⟩

theorem plain (d : Chart.D {} ρ [.call .RegularExpressionNonTerminator []] (part ++ rest) rest) :
    ∃ p, Grammar.spelling part = [p] ∧ p ∉ [10,13,8232,8233] := by
  obtain ⟨r,p,mem,eq,_,⟨sub⟩,guard⟩ := Notation.alternative_iff.mp
    (show Derives {} ρ [.call .RegularExpressionNonTerminator []] (part ++ rest) rest from ⟨d⟩)
  cases List.append_cancel_right eq
  exact single mem sub guard

theorem special (mem : r ∈ productions {} nt) (case' : specialCase nt r)
    (d : Chart.D {} ρ r.rhs (part ++ rest) rest)
    (check : r.check.holds {} (Grammar.spelling part) = true) (e : edge nt s = some t) :
    Valid s (Grammar.spelling part) t := by
  have cases' : nt = .RegularExpressionNonTerminator ∨ nt = .RegularExpressionFirstChar ∨
      nt = .RegularExpressionChar ∨ nt = .RegularExpressionClassChar := by
    unfold specialCase at case';split at case' <;> simp_all
  rcases cases' with rfl|rfl|rfl|rfl
  · obtain ⟨p,eq,ok⟩ := single mem d check
    rw [eq]
    simp at ok
    cases s <;> cases e <;> simp [Valid,good,allowed,walk,advance,ok]
  · change r ∈ rulesRegularExpressionFirstChar at mem
    simp only [rulesRegularExpressionFirstChar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> try contradiction
    obtain ⟨p,eq,ok⟩ := plain d
    rw [eq] at check ⊢
    simp [Condition.holds] at check
    simp at ok
    cases s <;> cases e <;> simp [Valid,good,allowed,walk,advance,ok,check]
  · change r ∈ rulesRegularExpressionChar at mem
    simp only [rulesRegularExpressionChar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> try contradiction
    obtain ⟨p,eq,ok⟩ := plain d
    rw [eq] at check ⊢
    simp [Condition.holds] at check
    simp at ok
    cases s <;> cases e <;> simp [Valid,good,allowed,walk,advance,ok,check]
  · change r ∈ rulesRegularExpressionClassChar at mem
    simp only [rulesRegularExpressionClassChar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> try contradiction
    obtain ⟨p,eq,ok⟩ := plain d
    rw [eq] at check ⊢
    simp [Condition.holds] at check
    simp at ok
    cases s <;> cases e <;> simp [Valid,good,allowed,walk,advance,ok,check]

theorem sound {body : List Atom} (d : Chart.D {} ρ body ts rest)
    (ok : steps body s = some t) : Valid s (Grammar.spelling (d.forest.flatMap Node.span)) t := by
  induction d generalizing s t with
  | done => cases ok;exact ⟨rfl,rfl⟩
  | @chars text _ _ _ _ ps eq _ ih =>
    rw [steps] at ok
    split at ok
    case isFalse => contradiction
    rename_i pass
    rw [Derivation.forest,List.flatMap_cons,Node.span,Grammar.spelling,List.flatMap_append]
    have text' : Valid s (Grammar.spelling (input ps)) (walk s text) := by
      rw [AnnexAudit.Priority.spelled,eq]
      exact ⟨pass,rfl⟩
    exact text'.append (ih ok)
  | @call nt r _ _ part tail body _ mem _ sub check _ first second =>
    rw [steps] at ok
    obtain ⟨next,enter,exit⟩ := Option.bind_eq_some_iff.mp ok
    have reads : Valid s (Grammar.spelling part) next := by
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (table nt) r mem) with c|all
      · exact special mem c sub check enter
      have row := List.all_eq_true.mp all s (member s)
      rw [enter,Bool.or_eq_true] at row
      rw [← List.append_cancel_right sub.forest_span]
      exact first (eq_of_beq (row.resolve_left (by simp)))
    rw [Derivation.forest,List.flatMap_cons,Node.span,Grammar.spelling,List.flatMap_append]
    exact reads.append (second exit)
  | _ => contradiction

end Literal

end Ecma262.RegExp.Reader.UnicodeDisplay
