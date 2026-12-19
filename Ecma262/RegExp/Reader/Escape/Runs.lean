module

public import Ecma262.RegExp.Reader.Escape.Base

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Runs
open Grammar

variable {m : Mode} {dir : Direction}

theorem no_clear (x : MatchState n) (base : Nat) : clearCaptures x base 0 = x := by
  have same : x.captures.zipIdx.map (fun (r,i) =>
      if base ≤ i ∧ i < base + 0 then none else r) = x.captures := by
    have f : (fun p : Option (CaptureRange n) × Nat =>
        if base ≤ p.2 ∧ p.2 < base + 0 then none else p.1) = Prod.fst := by
      funext p
      rw [ite_eq_right (by omega)]
    rw [f,List.zipIdx_map_fst]
  unfold clearCaptures
  rw [same]

def power (body : Matcher m dir) : Nat → Matcher m dir
  | 0 => emptyMatcher
  | n+1 => thenMatch body (power body n)

theorem exact_count (body : Matcher m dir) (n base : Nat) (greedy : Bool) :
    quantified body ⟨n,some n,greedy⟩ base 0 = power body n := by
  induction n with
  | zero =>
    funext input x k
    rw [quantified,repeatMatcher,power]; rfl
  | succ n ih =>
    funext input x k
    rw [quantified,repeatMatcher,power,thenMatch,← ih]
    have clear := congrArg MatchState.captures (no_clear x base)
    unfold clearCaptures at clear ⊢
    dsimp only at clear
    simp only [beq_iff_eq,Option.some.injEq,Nat.succ_ne_zero,↓reduceIte,
      bne_iff_ne,ne_eq,not_false_eq_true,Option.map_some,Nat.succ_sub_one,
      false_and,↓reduceDIte]
    rw [clear]
    rfl

theorem power_add (body : Matcher m dir) (a b : Nat) :
    thenMatch (power body a) (power body b) = power body (a + b) := by
  induction a with
  | zero => rw [power,Nat.zero_add]; rfl
  | succ n ih =>
    rw [power,Nat.succ_add,power,← ih]
    rfl

theorem sequence_power (body : Matcher m dir) (a b : Nat) :
    matchSequence (power body a) (power body b) = power body (a + b) := by
  cases dir
  · exact power_add body a b
  · rw [Nat.add_comm]; exact power_add body b a

def count (u : Unit16) : Shape → Option Nat
  | .empty => some 0
  | .literal (some x) => if u.val = x then some 1 else none
  | .sequence a b => do return (← count u a) + (← count u b)
  | .quantified (.literal (some x)) (some _) (some q) 0 =>
    if u.val = x ∧ q.maximum = some q.minimum then some q.minimum else none
  | _ => none

def point (m : Mode) (u : Unit16) : m.Character :=
  ⟨u.val,by cases m <;> simp <;> omega⟩

theorem character (u : Unit16) (rec : Record m) :
    characterMatcher (d := dir) rec u.val = some (literalMatcher rec (point m u)) := by
  unfold characterMatcher
  rw [dite_eq_left (show u.val < (if m == .bmp then 65536 else 1114112) from (point m u).isLt)]
  rfl

theorem sound (u : Unit16) (rec : Record m) (dir : Direction) (s : Shape) {n : Nat}
    (eq : count u s = some n) :
    s.denote rec dir = some (power (literalMatcher rec (point m u)) n) := by
  induction s generalizing n with
  | empty => cases eq; rfl
  | literal v =>
    cases v with
    | none => contradiction
    | some x =>
      rw [count] at eq
      split at eq
      · rename_i yes; subst x; cases eq
        rw [Shape.denote]
        exact character u rec
      · contradiction
  | sequence a b iha ihb =>
    rw [count] at eq
    cases left : count u a <;> cases right : count u b <;> simp [left,right] at eq
    subst n
    rw [Shape.denote,iha left,ihb right]
    exact congrArg some (sequence_power _ _ _)
  | quantified atom base q c sub =>
    clear sub
    cases atom <;> try contradiction
    case literal value =>
      cases value <;> try contradiction
      cases base <;> try contradiction
      cases q <;> try contradiction
      cases c <;> try contradiction
      rename_i x i q
      rw [count] at eq
      split at eq
      · rename_i h
        obtain ⟨rfl,hi⟩ := h
        cases eq
        cases q with
        | mk min max greedy =>
          change max = some min at hi
          subst max
          rw [Shape.denote]
          change (characterMatcher rec u.val).bind (fun body =>
            some (quantified (d := dir) body ⟨min,some min,greedy⟩ i 0)) = _
          rw [character]; exact congrArg some (exact_count _ _ _ _)
      · contradiction
  | _ => contradiction


/-- Equal shapes are sufficient. Additionally compare two shapes
that provably denote the same exact run. The chosen unit and count are
only suggestions. Both proofs check them against the entire shape. -/
def Compatible (u : Unit16) (n : Nat) (a b : Option Shape) : Prop :=
  (a.isSome = true ∧ a = b) ∨
  (a.bind (count u) = some n ∧ b.bind (count u) = some n)

instance (u : Unit16) (n : Nat) (a b : Option Shape) : Decidable (Compatible u n a b) := by
  unfold Compatible
  infer_instance

theorem agree {u : Unit16} {n : Nat} {a b : Node} {annex : Bool}
    (ok : Compatible u n ((describe a annex a []).map Subtype.val)
      ((describe b annex b []).map Subtype.val)) (rec : Record m) :
    compile a annex rec = compile b annex rec := by
  rcases ok with ⟨yes,same⟩ | ⟨left,right⟩
  · obtain ⟨sh,yes⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨x,_,ex⟩ := Option.map_eq_some_iff.mp yes
    obtain ⟨y,_,ey⟩ := Option.map_eq_some_iff.mp (same.symm.trans yes)
    exact sameCompile x.property y.property (ex.trans ey.symm) rec
  · obtain ⟨x,hx,ex⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨y,hy,ey⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨dx,_,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨dy,_,rfl⟩ := Option.map_eq_some_iff.mp hy
    unfold compile compileSubpattern
    rw [dx.property,dy.property,sound _ _ _ _ ex,sound _ _ _ _ ey]

end Ecma262.RegExp.Reader.Respell.Runs
