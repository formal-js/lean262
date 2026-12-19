module

public import Ecma262.Runtime.SourceBounds.Acceptance
public import Ecma262.Runtime.SourceTranslation.Operators

@[expose] public section

namespace Ecma262.Runtime.SourceBounds
open Grammar JSONScript ScriptSyntax SourceTranslation

set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

/-- The generated StringLiteral alternatives cannot contain either
legacy numeric literal production. Octal escapes are separate. -/
def stringTag (nt : NT) :=
  nt == .SourceCharacter || nt == .LineTerminatorSequence || nt == .CodePoint ||
  nt == .DecimalDigit || nt == .OctalDigit || nt == .NumericLiteralSeparator ||
    (NT.HexDigits.ctorIdx ≤ nt.ctorIdx && nt.ctorIdx ≤ NT.Hex4Digits.ctorIdx)

def stringAtom : Atom → Bool
  | .call nt _ => stringTag nt
  | .token .. => false
  | .opt a => stringAtom a
  | _ => true

theorem string_closure (c : Config) (nt : NT) :
    (!stringTag nt || (productions c nt).all fun r => r.rhs.all stringAtom) = true := by
  cases nt <;> rfl

theorem string_cons : (a::as).all stringAtom ↔ stringAtom a ∧ as.all stringAtom := by simp

def Free (k : NT) (xs : List Node) := ∀ x ∈ xs, x.contains k = false

theorem Free.cons (h : x.contains k = false) (tail : Free k xs) : Free k (x::xs) :=
  List.forall_mem_cons.mpr ⟨h,tail⟩

theorem parent_free {t : Node} (miss : t.symbol ≠ some k) (inside : Free k t.children) :
    t.contains k = false := by
  have each : (t.children.map (Node.contains k)).any id = false := by
    simp [List.any_eq_false]
    exact inside
  unfold Node.contains
  have shape : ∀ f : Node → List Bool → Bool, t.fold f = f t (t.children.map (Node.fold f)) := by
    intro f
    cases t <;> simp only [Node.fold,Node.children,Supplemental.fold_children,List.map_nil]
  rw [shape]
  change ((t.symbol == some k) || (t.children.map (Node.contains k)).any id) = false
  simp [each,miss]

theorem lexical_free (bad : stringTag k = false)
    (d : Derivation c (productions c) env body start finish)
    (ok : body.all stringAtom) : Free k d.forest := by
  induction d with
  | done => simp [Free,Derivation.forest]
  | chars _ _ ih | char _ _ ih | word _ _ ih =>
    exact .cons rfl (ih (string_cons.mp ok).2)
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (string_cons.mp ok).2
  | take _ ih => exact ih (string_cons.mpr (string_cons.mp ok))
  | @call nt r _ _ _ _ _ _ rule _ _ _ _ inside next =>
    obtain ⟨a,b⟩ := string_cons.mp ok
    change stringTag _ = true at a
    have all := string_closure c nt
    rw [a] at all
    refine .cons (parent_free ?_ (inside (List.all_eq_true.mp all _ rule))) (next b)
    intro same
    cases same
    rw [bad] at a
    contradiction
  | token => have bad := (string_cons.mp ok).1; contradiction

variable {n : Nat} {r : Realm} {opts : Options}

theorem numeric {ts : Grammar.Stream} (p : Parse c .StringLiteral [] ts) (t : Token) (strict : Bool) :
    validNumeric strict (.token .StringLiteral t [root p]) = true := by
  have clear (k : NT) (bad : stringTag k = false) :
      Node.contains k (.token .StringLiteral t [root p]) = false := by
    apply parent_free
    · intro same
      cases same
      contradiction
    · have f := lexical_free bad p rfl
      rw [Quoted.singleton] at f
      exact f
  simp [validNumeric,clear .LegacyOctalIntegerLiteral rfl,clear .NonOctalDecimalIntegerLiteral rfl]

theorem sv {p : Quotation n} (decoded : stringUnits (root p) = some (letters n)) :
    stringSV (root p) = fromUnits (letters n) := by rw [stringSV,decoded]; rfl

theorem no_value {n : Nat} (large : 2^53 ≤ n) :
    ¬ ∃ s : JSString, s.val = letters n := by
  rintro ⟨s,h⟩
  have bound := s.property
  rw [h,letters,List.length_replicate] at bound
  exact Nat.not_lt.mpr large bound

/-- The ordinary String result is still immediately available when
representable. Otherwise the mandatory value has no resolution. -/
def programOf (units : Units) : Program Value :=
  match fromUnits units with
  | some s => .done (.string s)
  | none => required none

abbrev literalProgram (n : Nat) := programOf (letters n)

/-- The lowered string literal. -/
def codeOf (units : Units) : IR.Code :=
  match fromUnits units with
  | some s => .literal (.string s)
  | none => .missingString

theorem codeOf_eval (r : Realm) (units : Units) :
    (codeOf units : IR.Code).denote r = (do return .value (← programOf units)) := by
  unfold codeOf programOf
  split <;> rfl

abbrev literalCode (n : Nat) : IR.Code := codeOf (letters n)


theorem root_form {ts : Grammar.Stream} (p : Parse c .StringLiteral [] ts) :
    ∃ a b c, root p = .production .StringLiteral a b c := by
  cases p with
  | call _ _ _ _ rest => cases rest; exact ⟨_,_,_,rfl⟩

/-- Any lexical derivation of a StringLiteral with defined decoding.
Only the escape restrictions of the actual strictness mode are needed.
The decoded width can differ from the source width. -/
theorem string_program {units : Units} (cfg : Config) (t : Token)
    (p : Parse c .StringLiteral [] (input t.text))
    (decoded : stringUnits (root p) = some units)
    (v : validString cfg.strict (root p)) :
    Syntax.token r cfg .StringLiteral (.token .StringLiteral t [root p]) =
      .ok (Syntax.result (codeOf units)) := by
  have num := numeric p t cfg.strict
  have str := string_valid t (root p) cfg.strict v
  obtain ⟨a,b,d,eq⟩ := root_form p
  rw [eq] at num str v decoded ⊢
  simp only [Syntax.token,num,str,Bool.and_self,literalValue,v,guard,ite_true,
    stringSV,decoded,codeOf]
  by_cases small : units.length < 2^53
  · simp [fromUnits,small]
    rfl
  · simp [fromUnits,small,Nat.le_of_not_lt small]
    rfl

theorem literal_piece (p : Quotation n)
    (decoded : stringUnits (root p) = some (letters n)) (valid : ∀ s, validString s (root p))
    (env : Env) :
    Gives r opts (.token .StringLiteral (value n) (Build.lexical p env).forest)
      (.expr {code := literalCode n}) := by
  rw [Build.lexical_forest]
  unfold Gives
  funext path cfg tail
  change (do return ofPart (← Syntax.token r cfg .StringLiteral
    (.token .StringLiteral (value n) [root p]))) = _
  erw [string_program cfg (value n) p decoded (valid _)]
  rfl

end Ecma262.Runtime.SourceBounds
