module

public import Ecma262.Grammar.TokenAudit.Common

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary.Words
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- In the selected lexical categories, an LF can only occur in a line
continuation inside a quoted string. In that case the spelling just before
it ends in reverse solidus or reverse solidus followed by CR. -/
def Shield (quoted : Bool) (word : List Nat) : Prop :=
  ∀ pre post, word = pre ++ 10 :: post →
    quoted = true ∧ ∃ l, pre = l ++ [92] ∨ pre = l ++ [92,13]

variable {quoted : Bool} {x y : List Nat}

theorem Shield.clean (h : 10 ∉ x) : Shield quoted x := by
  rintro pre post rfl
  exact (h (by simp)).elim

theorem Shield.append (a : Shield quoted x) (b : Shield quoted y) : Shield quoted (x ++ y) := by
  intro pre post eq
  rcases List.append_eq_append_iff.mp eq with ⟨mid,rfl,tail⟩|⟨mid,rfl,tail⟩
  · obtain ⟨yes,l,h|h⟩ := b mid post tail
    · exact ⟨yes,x ++ l,.inl (by rw [h,List.append_assoc])⟩
    · exact ⟨yes,x ++ l,.inr (by rw [h,List.append_assoc])⟩
  · cases mid with
    | nil =>
      obtain ⟨_,_,bad|bad⟩ := b [] post tail.symm
      all_goals simp at bad
    | cons p ms =>
      obtain ⟨rfl,_⟩ := List.cons.inj tail
      exact a pre ms rfl

/-- The intervals below refer to the generated enumeration. The closure
test checks every enabled right-hand side, including Annex B replacements. -/
def allowed (quoted : Bool) (k : NT) : Bool :=
  decide (NT.PrivateIdentifier.ctorIdx ≤ k.ctorIdx ∧ k.ctorIdx ≤ NT.HexDigit.ctorIdx) ||
  decide (NT.EscapeSequence.ctorIdx ≤ k.ctorIdx ∧ k.ctorIdx ≤ NT.RegularExpressionFlags.ctorIdx) ||
  (quoted && decide (NT.StringLiteral.ctorIdx ≤ k.ctorIdx ∧ k.ctorIdx ≤ NT.LineContinuation.ctorIdx)) ||
  decide (NT.SingleLineComment.ctorIdx ≤ k.ctorIdx ∧ k.ctorIdx ≤ NT.HashbangComment.ctorIdx) ||
  decide (NT.SingleLineDelimitedComment.ctorIdx ≤ k.ctorIdx ∧
    k.ctorIdx ≤ NT.SingleLineDelimitedCommentSequence.ctorIdx) ||
  [NT.WhiteSpace,.CodePoint,.SingleLineHTMLOpenComment].contains k

def atom (quoted : Bool) : Atom → Bool
  | .call n _ => allowed quoted n
  | .chars xs => !xs.contains 10
  | .char cl => !cl.accepts 10
  | .look .. => true
  | .opt a => atom quoted a
  | _ => false

def exceptional (c : Config) (quoted : Bool) (cond : Condition) : List Atom → Bool
  | [.call .SourceCharacter _] => !cond.holds c [10]
  | [.chars [92],.call .LineTerminatorSequence _] => quoted
  | _ => false

def row (c : Config) (quoted : Bool) (r : Rule) :=
  r.rhs.all (atom quoted) || exceptional c quoted r.check r.rhs

def certificate (c : Config) (quoted : Bool) :=
  (List.range (NT.ClassControlLetter.ctorIdx+1)).all fun i =>
    let k := NT.ofNat i
    !allowed quoted k || (productions c k).all (row c quoted)

theorem checked (c : Config) (quoted : Bool) : certificate c quoted = true := by
  rcases c with ⟨_|_,_|_,_,_,_,_⟩ <;> cases quoted <;> rfl

variable {c : Config} {ρ : Env} {part rest ts : Stream} {atoms : List Atom}

theorem checked_row (good : allowed quoted nt) (mem : r ∈ productions c nt) :
    row c quoted r = true := by
  have bound : nt.ctorIdx < NT.ClassControlLetter.ctorIdx+1 := by cases nt <;> decide
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  have check := List.all_eq_true.mp (checked c quoted) _ (List.mem_range.mpr bound)
  dsimp only at check
  rw [eq,good] at check
  exact List.all_eq_true.mp check _ mem

private theorem source (d : Derivation c (productions c) ρ [.call .SourceCharacter args] ts rest)
    (eq : ts = part ++ rest) : ∃ n, spelling part = [n] := by
  cases d with
  | call member _ sub _ next =>
    cases next
    cases List.append_cancel_right eq
    cases List.mem_singleton.mp (show _ ∈ rulesSourceCharacter from member)
    generalize h : part ++ rest = initial at sub
    cases sub with
    | @char _ _ _ _ _ p _ more =>
      cases more
      have e : part = input [p] := List.append_cancel_right h
      exact ⟨p.val,by rw [e]; rfl⟩


private theorem chars {u : List Nat}
    (d : Derivation c (productions c) ρ (.chars u :: atoms) ts rest)
    (eq : ts = part ++ rest) :
    ∃ tail, spelling part = u ++ spelling tail ∧ Derives c ρ atoms (tail ++ rest) rest := by
  cases d with
  | chars text next =>
    obtain ⟨tail,rfl⟩ := next.suffix
    rw [← List.append_assoc] at eq
    rw [← List.append_cancel_right eq]
    exact ⟨_,by rw [Ecma262.Grammar.spelling_append,Notation.spelling_input,text],
      ⟨next⟩⟩

private theorem empty (d : Derives c ρ [] (part ++ rest) rest) : spelling part = [] := by
  obtain ⟨d⟩ := d
  generalize h : part ++ rest = initial at d
  cases d
  rw [List.append_cancel_right (h.trans (List.nil_append _).symm)]
  rfl

private theorem seq_word (d : Derivation c (productions c) ρ [.call .LineTerminatorSequence args] ts rest)
    (eq : ts = part ++ rest) : (∃ n, spelling part = [n]) ∨ spelling part = [13,10] := by
  cases d with
  | call member _ sub _ next =>
    cases next
    cases List.append_cancel_right eq
    change _ ∈ rulesLineTerminatorSequence at member
    simp only [rulesLineTerminatorSequence,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    · obtain ⟨_,e,h⟩ := chars sub rfl
      exact .inl ⟨10,by rw [e,empty h]; rfl⟩
    · obtain ⟨tail,e,⟨h⟩⟩ := chars sub rfl
      generalize f : tail ++ rest = start at h
      cases h with
      | look _ last =>
        subst start
        exact .inl ⟨13,by rw [e,empty ⟨last⟩]; rfl⟩
    · obtain ⟨_,e,h⟩ := chars sub rfl
      exact .inl ⟨8232,by rw [e,empty h]; rfl⟩
    · obtain ⟨_,e,h⟩ := chars sub rfl
      exact .inl ⟨8233,by rw [e,empty h]; rfl⟩
    · obtain ⟨_,e,⟨h⟩⟩ := chars sub rfl
      obtain ⟨_,e',h'⟩ := chars h rfl
      exact .inr (by rw [e,e',empty h']; rfl)

private theorem escaped (d : Derivation c (productions c) ρ
    [.chars [92],.call .LineTerminatorSequence args] ts rest)
    (eq : ts = part ++ rest) : Shield true (spelling part) := by
  obtain ⟨_,start,⟨more⟩⟩ := chars d eq
  rcases seq_word more rfl with ⟨n,endWord⟩|endWord
  · rw [start,endWord]
    rintro (_|⟨p,_|⟨q,xs⟩⟩) post e
    · simp at e
    · cases e; exact ⟨rfl,[],.inl rfl⟩
    · simp at e
  · rw [start,endWord]
    rintro (_|⟨p,_|⟨q,_|⟨t,xs⟩⟩⟩) post e
    · simp at e
    · simp at e
    · cases e; exact ⟨rfl,[],.inr rfl⟩
    · simp at e

theorem exceptional_word {cond : Condition}
    (ok : exceptional c quoted cond atoms)
    (read : Derivation c (productions c) ρ atoms (part ++ rest) rest)
    (check : cond.holds c (spelling part)) : Shield quoted (spelling part) := by
  unfold exceptional at ok
  split at ok <;> try contradiction
  · obtain ⟨n,eq⟩ := source read rfl
    apply Shield.clean
    rw [eq,List.mem_singleton]
    rintro rfl
    rw [eq] at check
    simp [check] at ok
  · subst quoted
    exact escaped read rfl

theorem derived (d : Derivation c (productions c) ρ atoms ts rest)
    (ok : atoms.all (atom quoted)) (eq : ts = part ++ rest) : Shield quoted (spelling part) := by
  induction d generalizing part with
  | done =>
    rw [List.append_cancel_right (eq.symm.trans (List.nil_append _).symm)]
    exact Shield.clean (by decide)
  | chars text next ih =>
    obtain ⟨tail,rfl⟩ := next.suffix
    rw [← List.append_assoc] at eq
    rw [← List.append_cancel_right eq, Ecma262.Grammar.spelling_append, Notation.spelling_input,text]
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp ok
    exact (Shield.clean (by simpa [atom] using first)).append (ih later rfl)
  | @char cl _ _ _ _ p hit next ih =>
    obtain ⟨tail,rfl⟩ := next.suffix
    change input [p] ++ (_ ++ _) = _ at eq
    rw [← List.append_assoc] at eq
    rw [← List.append_cancel_right eq, Ecma262.Grammar.spelling_append, Notation.spelling_input]
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp ok
    refine (Shield.clean ?_).append (ih later rfl)
    simp only [List.map_cons,List.map_nil,List.mem_singleton]
    intro bad
    have : p = 10 := Fin.ext bad.symm
    subst p
    simp [atom,hit] at first
  | noLT | word | token => have := (Bool.and_eq_true_iff.mp ok).1; contradiction
  | take _ ih => exact ih ok eq
  | look _ _ ih | skip _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2 eq
  | call member _ sub check next inner later =>
    obtain ⟨tail,rfl⟩ := next.suffix
    rw [← List.append_assoc] at eq
    rw [← List.append_cancel_right eq,Ecma262.Grammar.spelling_append]
    obtain ⟨first,remaining⟩ := Bool.and_eq_true_iff.mp ok
    refine Shield.append ?_ (later remaining rfl)
    rcases Bool.or_eq_true_iff.mp (checked_row (quoted := quoted) first member) with normal|special
    · exact inner normal rfl
    · exact exceptional_word special sub check

theorem lexical_word {chunk endPos : Source} (good : allowed quoted nt)
    (read : lexical c nt (chunk ++ endPos) endPos) : Shield quoted (chunk.map Fin.val) := by
  obtain ⟨d⟩ := read
  rw [←Notation.spelling_input]
  exact derived d (by simp [atom,good]) List.map_append

end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary.Words
