module

public import Ecma262.RegExp.Reader.Escape.Periodic.Base

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic
open Grammar Mixed.Segments

/-- Literal characters in execution order. Flattening uses the parsed
character value, so a token spelling is never mistaken for the code
point it denotes. The accumulator is the unconsumed suffix. -/
def collect : Shape → List Nat → Option (List Nat)
  | .empty, rest => some rest
  | .literal (some p), rest => some (p :: rest)
  | .sequence x y, rest => do collect x (← collect y rest)
  | .modified [] [] x, rest => collect x rest
  | _, _ => none

variable {m : Mode}

noncomputable def matchesText (r : Record m) : List Nat → Option (Matcher m .forward)
  | [] => some emptyMatcher
  | p::ps => join (characterMatcher r p) (matchesText r ps)

theorem matches_append (r : Record m) (ps tail : List Nat) :
    matchesText r (ps ++ tail) = join (matchesText r ps) (matchesText r tail) := by
  induction ps with
  | nil => exact (empty_join _).symm
  | cons p ps ih => rw [List.cons_append,matchesText,matchesText.eq_2 r p ps,ih,assoc]

theorem modifiers (r : Record m) : updateModifiers r [] [] = r := by
  simp [updateModifiers]

theorem collect_sound (r : Record m) (s : Shape) {tail ps : List Nat}
    (ok : collect s tail = some ps) :
    matchesText r ps = join (s.denote r .forward) (matchesText r tail) := by
  induction s generalizing tail ps with
  | empty => cases ok; exact (empty_join _).symm
  | literal v =>
    cases v with
    | none => contradiction
    | some p => cases ok; rfl
  | sequence a b ih jh =>
    obtain ⟨next,right,left⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih left,jh right,assoc]
    rfl
  | modified add remove body ih =>
    cases add <;> cases remove <;> try contradiction
    rw [Shape.denote,modifiers]
    exact ih ok
  | _ => contradiction

def copies (ps : List Nat) (n : Nat) := (List.replicate n ps).flatten

theorem copies_succ (ps : List Nat) (n : Nat) :
    copies ps (n+1) = ps ++ copies ps n := by
  simp [copies,List.replicate_succ]

theorem copies_snoc (ps : List Nat) (n : Nat) :
    copies ps (n+1) = copies ps n ++ ps := by
  simp [copies,List.replicate_succ']

theorem copies_length (ps : List Nat) (n : Nat) :
    (copies ps n).length = n * ps.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies_snoc,List.length_append,ih,Nat.succ_mul]

/-- A nonempty repetition demands a compiled body. The zero case
would lose the distinction between a failed compilation and an
empty matcher. -/
theorem matches_copies (r : Record m) (ps : List Nat) (n : Nat) :
    matchesText r (copies ps (n+1)) =
      (matchesText r ps).map (fun body => Runs.power body (n+1)) := by
  induction n with
  | zero =>
    rw [copies_succ,matches_append]
    cases matchesText r ps <;> rfl
  | succ n ih =>
    rw [copies_succ,matches_append,ih]
    cases matchesText r ps <;> rfl

def plain (annex : Bool) (tree : Node) : Option (List Nat) :=
  (shape annex tree).bind fun s => collect s []

theorem plain_correct (r : Record m) {annex : Bool} {tree : Node} {ps : List Nat}
    (read : plain annex tree = some ps) :
    compile tree annex r = (matchesText r ps).map (compilePattern r) := by
  obtain ⟨s,found,ok⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨entry,_,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [compile,compileSubpattern,entry.property,collect_sound r _ ok,matchesText,join_empty]
  cases Shape.denote r .forward entry.val <;> rfl


/-- A candidate must reparse as exactly one quantified term with no
capturing subexpressions. Only counts justified by the input size
are ever expanded, even if the candidate came from a cached spelling. -/
def unpack (size : Nat) : Shape → Option (List Nat)
  | .sequence .empty (.quantified body (some _) (some q) 0) => do
    let ps ← collect body []
    if q.maximum = some q.minimum ∧ 0 < q.minimum ∧ 0 < ps.length ∧
        q.minimum * ps.length = size then
      return copies ps q.minimum
    else none
  | _ => none

theorem unpack_sound (r : Record m) (s : Shape) {ps size}
    (ok : unpack size s = some ps) : s.denote r .forward = matchesText r ps := by
  unfold unpack at ok
  split at ok
  · rename_i body base q
    obtain ⟨xs,read,pass⟩ := Option.bind_eq_some_iff.mp ok
    split at pass
    · rename_i conditions
      obtain ⟨exactCount,pos,_⟩ := conditions
      rcases q with ⟨_|n,max,greedy⟩
      · contradiction
      change max = some (n+1) at exactCount
      subst max
      cases pass
      have equ := collect_sound r _ read
      rw [matchesText,join_empty] at equ
      rw [matches_copies,equ]
      simp only [Shape.denote,Option.bind_eq_bind,Option.bind]
      cases body.denote r .forward with
      | none => rfl
      | some matcher =>
        simp only [Runs.exact_count]
        rfl
    · contradiction
  · contradiction

def expanded (annex : Bool) (size : Nat) (tree : Node) : Option (List Nat) :=
  (shape annex tree).bind (unpack size)

theorem equivalent (r : Record m) {annex : Bool} {old new : Node} {ps : List Nat}
    (original : plain annex old = some ps) (rewritten : expanded annex ps.length new = some ps) :
    compile old annex r = compile new annex r := by
  obtain ⟨s,found,ok⟩ := Option.bind_eq_some_iff.mp rewritten
  obtain ⟨entry,_,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [plain_correct r original,compile,compileSubpattern,entry.property,unpack_sound r _ ok]
  cases matchesText r ps <;> rfl

end Ecma262.RegExp.Reader.Respell.Periodic
