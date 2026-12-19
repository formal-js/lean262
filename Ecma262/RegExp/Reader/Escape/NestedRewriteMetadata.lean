module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteAtoms

@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

def write (ts : Grammar.Stream) : Grammar.Stream :=
  ts.flatMap fun t => input (t.text.flatMap chunk)

theorem write_append (ts us : Grammar.Stream) : write (ts ++ us) = write ts ++ write us :=
  List.flatMap_append

theorem write_input (ps : Source) : write (input ps) = input (ps.flatMap chunk) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change write (input [p] ++ input ps) = _
    rw [write_append,ih,List.flatMap_cons]
    simp [write,input]

def Free (ts : Grammar.Stream) := 91 ∉ spelling ts ∧ 92 ∉ spelling ts

variable {ts rest part : Grammar.Stream} {ps : Source} {nt : NT} {r : Rule} {c : Config}
    {ρ : Env} {body : List Atom}

theorem Free.tail (h : Free (ts ++ rest)) : Free rest :=
  ⟨fun m => h.1 (by unfold spelling;rw [List.flatMap_append];exact List.mem_append_right _ m),
   fun m => h.2 (by unfold spelling;rw [List.flatMap_append];exact List.mem_append_right _ m)⟩

theorem Free.fixed (h : Free (input ps ++ rest)) {ns} (read : ps.map Fin.val = ns) {p : Nat}
    (mem : p ∈ ns) (blocked : p = 91 ∨ p = 92) : False := by
  have starts : spelling (input ps) = ns := by
    rw [← read]
    clear h read;induction ps <;> simp_all [spelling,input]
  have bad : p ∈ spelling (input ps ++ rest) := by
    unfold spelling;rw [List.flatMap_append]
    apply List.mem_append_left;change p ∈ spelling (input ps);rwa [starts]
  rcases blocked with rfl|rfl
  · exact h.1 bad
  exact h.2 bad

def stable (ns : List Nat) := ns.all (fun n => ![47,10,13,8232,8233].contains n)

theorem stable_text {ns} (h : stable ns = true) (read : ps.map Fin.val = ns) :
    write (input ps) = input ps := by
  rw [write_input]
  congr 1
  subst ns
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [stable,List.map_cons,List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at h
    rw [List.flatMap_cons,chunk_same p (by have u := h.1;simp at u;simpa using u),ih h.2];rfl

/-- The non-recursive operands of the matcher constructors are retained
verbatim. The closure under calls here is checked on generated productions. -/
def opaqueNT : NT → Bool
  | .Quantifier | .QuantifierPrefix | .DecimalDigits | .NumericLiteralSeparator | .DecimalDigit
  | .RegularExpressionModifiers | .RegularExpressionModifier | .GroupSpecifier | .GroupName
  | .RegExpIdentifierName | .RegExpIdentifierStart | .RegExpIdentifierPart | .IdentifierStartChar
  | .IdentifierPartChar | .UnicodeIDStart | .UnicodeIDContinue
  | .UnicodeLeadSurrogate | .UnicodeTrailSurrogate => true
  | _ => false

def fixedAtom : Atom → Bool
  | .call n _ => opaqueNT n
  | .chars text => stable text
  | .char .idStart | .char .idContinue | .char .lead | .char .trail => true
  | _ => false

def blocked : List Atom → Bool
  | .chars txt :: _ => txt.contains 92 || txt.contains 91
  | _ => false

theorem unblocked (d : Chart.D c ρ body ts rest) (free : Free ts) : blocked body = false := by
  cases d with
  | chars h _ =>
    apply Bool.eq_false_iff.mpr
    intro failure
    unfold blocked at failure
    simp at failure
    rcases failure with mem|mem
    · exact free.fixed h mem (.inr rfl)
    · exact free.fixed h mem (.inl rfl)
  | _ => rfl

theorem group_rules (op : opaqueNT nt = true) (mem : r ∈ productions c nt)
    (allowed : blocked r.rhs = false) : r.rhs.all fixedAtom = true := by
  have check : (productions c nt).all (fun r => blocked r.rhs || r.rhs.all fixedAtom) = true := by
    unfold opaqueNT at op
    split at op <;> first | rfl | contradiction
  have h := List.all_eq_true.mp check _ mem
  simpa [allowed] using h

theorem fixed_character {k : Grammar.Class} {p : CodePoint}
    (atom : fixedAtom (.char k) = true) (read : k.accepts p = true) : chunk p = [p] := by
  apply chunk_same
  intro mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h <;> cases k <;> first | contradiction | (unfold Class.accepts at read;rw [h] at read; contradiction)

theorem stable_part (d : Chart.D c ρ body (part ++ rest) rest)
    {e : Chart.D c ρ body (write (part ++ rest)) (write rest)}
    (eq : e.forest = d.forest) : write part = part := by
  have a := e.forest_span
  rw [eq,write_append] at a
  exact (List.append_cancel_right a).symm.trans (List.append_cancel_right d.forest_span)


theorem rerun (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (free : Free ts) (ok : body.all fixedAtom = true) :
    ∃ e : Chart.D c ρ body (write ts) (write rest),
      recursivelyOrdered e ∧ e.forest = d.forest := by
  induction d with
  | done => exact ⟨.done,trivial,rfl⟩
  | @chars _ _ _ tail _ ps h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨e,p,f⟩ := ih free.tail ok.2
    rw [write_append,stable_text ok.1 h]
    exact ⟨.chars h e,p,by rw [Derivation.forest,Derivation.forest,f]⟩
  | @char _ _ tail _ k p h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨e,o,f⟩ := ih (Free.tail (ts := input [p]) free) ok.2
    rw [show write (⟨[p],false,[]⟩ :: tail) = ⟨[p],false,[]⟩ :: write tail by
      change write (input [p] ++ tail) = _
      rw [write_append,write_input,List.flatMap_singleton,fixed_character ok.1 h]; rfl]
    exact ⟨.char h e,o,by rw [Derivation.forest,Derivation.forest,f]⟩
  | @call nt rule ρ args part tail _ _ mem on sub check _ left right =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have op : opaqueNT nt = true := ok.1
    have unranked : nt ≠ .RegExpUnicodeEscapeSequence := by intro eq;subst nt;contradiction
    have result := left free (group_rules op mem (unblocked sub free))
    obtain ⟨y,yp,yf⟩ := right free.tail ok.2
    have fixed : write part = part := by
      obtain ⟨_,_,eq⟩ := result;exact stable_part sub eq
    rw [write_append,fixed] at result ⊢
    obtain ⟨x,xp,xf⟩ := result
    refine ⟨.call (part := part) (ts := write tail) mem on x check y,?_,?_⟩
    · simp only [recursivelyOrdered,Priority.obeys]
      exact ⟨by simp [orderedChoice,main,unranked],xp,yp⟩
    rw [Derivation.forest,Derivation.forest,xf,yf]
  | _ => simp only [List.all_cons,Bool.and_eq_true] at ok;have bad := ok.1;contradiction

end Ecma262.RegExp.Reader.NestedRewrite
