module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteProtected

@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

/-- Substitutions at raw delimiter positions. Each untouched prefix is
a completed lexical fragment, which may itself contain any number of
escapes and lexical classes. -/
inductive Plan : Grammar.Stream → Grammar.Stream → Prop
  | keep {xs} (valid : Valid .outside (spelling xs) .outside) : Plan xs xs
  | next {pre p xs ys} (valid : Valid .outside (spelling pre) .outside) (h : trigger p)
      (more : Plan xs ys) :
      Plan (pre ++ (input [p] ++ xs)) (pre ++ (input (chunk p) ++ ys))

variable {xs ys ts us rest : Grammar.Stream} {p : CodePoint}
    {c : Config} {ρ : Env} {body : List Atom}

theorem Plan.nil : Plan [] [] := .keep ⟨rfl,rfl⟩

theorem Plan.prefix (head : Valid .outside (spelling ts) .outside) (tail : Plan xs ys) :
    Plan (ts ++ xs) (ts ++ ys) := by
  cases tail with
  | @keep xs valid =>
    apply Plan.keep
    rw [show spelling (ts ++ xs) = spelling ts ++ spelling xs from List.flatMap_append]
    exact head.append valid
  | @next pre p _ _ valid h more =>
    have joined : Valid .outside (spelling (ts ++ pre)) .outside := by
      rw [show spelling (ts ++ pre) = spelling ts ++ spelling pre from List.flatMap_append]
      exact head.append valid
    simpa only [List.append_assoc] using next joined h more

theorem Plan.join (a : Plan xs ys) (b : Plan ts us) : Plan (xs ++ ts) (ys ++ us) := by
  induction a with
  | keep valid => exact Plan.prefix valid b
  | next valid h _ ih => simpa only [List.append_assoc] using next valid h ih

theorem Plan.point (plain : [p.val] ∉ SyntaxCharacter) :
    Plan (input [p]) (input (chunk p)) := by
  by_cases h : trigger p
  · simpa only [List.nil_append,List.append_nil] using next (pre := []) ⟨rfl,rfl⟩ h nil
  rw [chunk_same p h]
  apply keep
  simp [trigger] at h
  simp [SyntaxCharacter] at plain
  rw [Notation.spelling_input];simp [Valid,allowed,walk,good,advance,h,plain]

theorem Plan.delta (a : Plan xs ys) (b : Delta ts us) : Delta (xs ++ ts) (ys ++ us) := by
  cases a with
  | keep => exact b.left _
  | @next pre p left right _ h _ =>
    simpa only [List.append_assoc] using Delta.change pre h (left ++ ts) (right ++ us)

theorem Plan.valid (a : Plan xs ys) : Valid .outside (spelling ys) .outside := by
  induction a with
  | keep valid => exact valid
  | @next pre p left right valid h _ ih =>
    rw [show spelling (pre ++ _) = spelling pre ++ spelling (input (chunk p) ++ right)
      from List.flatMap_append,
      show spelling (input (chunk p) ++ right) = spelling (input (chunk p)) ++ spelling right
      from List.flatMap_append,Notation.spelling_input]
    apply valid.append
    refine Valid.append ?_ ih
    rcases triggered h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem input_append (a b : Source) : input (a ++ b) = input a ++ input b := List.map_append

theorem canonical (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (ok : body.all safeAtom = true) :
    input (Inverse.pts (d.forest.flatMap Node.span)) = d.forest.flatMap Node.span := by
  have glue {as bs} (a : input (Inverse.pts as) = as) (b : input (Inverse.pts bs) = bs) :
      input (Inverse.pts (as ++ bs)) = as ++ bs := by
    rw [show Inverse.pts (as ++ bs) = Inverse.pts as ++ Inverse.pts bs from List.flatMap_append,
      input_append,a,b]
  induction d with
  | done => rfl
  | char _ _ ih | chars _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [Derivation.forest,List.flatMap_cons,Node.span]
    exact glue (by rw [Inverse.pts_input]) (ih ok.2)
  | skip _ ih | look _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih ok.2
  | take _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih (by rw [List.all_cons,Bool.and_eq_true];exact ok)
  | @call nt _ _ _ _ _ _ _ mem _ sub _ _ ih next =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have known : role nt ≠ .unknown := by have a := ok.1;simpa [safeAtom] using a
    have eq := ih (safe_rule main known mem)
    rw [List.append_cancel_right sub.forest_span] at eq
    rw [Derivation.forest,List.flatMap_cons,Node.span]
    exact glue eq (next ok.2)
  | _ => rw [List.all_cons,Bool.and_eq_true] at ok;have bad := ok.1;contradiction

end Ecma262.RegExp.Reader.EscapedRewrite
