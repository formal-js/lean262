module

public import Ecma262.Runtime.SourceAgreement.Shape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement
open Grammar ASI SourceCode SourceRejection

variable {entry : Entry} {f : Features} {src : Source}

abbrev Parsed (entry : Entry) (f : Features) (src : Source) :=
  RefinedText (entry.config f) entry.goal [] src

def Ambiguous (entry : Entry) (f : Features) (src : Source) :=
  ∃ x y, Parsed entry f src x ∧ Parsed entry f src y ∧ shape x ≠ shape y

theorem StaticConflict.ambiguous (bad : StaticConflict entry f src) : Ambiguous entry f src := by
  obtain ⟨x,y,a,b,h,k⟩ := bad
  refine ⟨x,y,a,b,?_⟩
  intro same
  have eq := (shape_iff (by cases entry <;> rfl) a.text b.text).mp same
  rw [eq,k] at h
  contradiction

theorem unambiguous (ok : ¬Ambiguous entry f src) : Agreement entry f src :=
  no_conflict (fun h => ok h.ambiguous)

/-- Keep genuine ambiguity separate from static-semantic disagreement.
A conflict of ordinary checks refutes Agreement precisely when regular
expression literals are valid, by conflict_iff. -/
inductive Classification (entry : Entry) (f : Features) (src : Source) where
  | absent (empty : ∀ t, ¬Parsed entry f src t)
  | unique (t : Node) (ok : Parsed entry f src t) (only : ∀ u, Parsed entry f src u → t = u)
  | multiple (t u : Node) (a : Parsed entry f src t) (b : Parsed entry f src u)
      (different : shape t ≠ shape u) (compatible : ¬StaticConflict entry f src)
  | conflict (t u : Node) (a : Parsed entry f src t) (b : Parsed entry f src u)
      (different : shape t ≠ shape u)
      (ok : check entry f t = .ok ()) (error : check entry f u = .error .syntaxError)

private def checkOK (entry : Entry) (f : Features) (x : Node) := (check entry f x).isOk

private def checkFailed (entry : Entry) (f : Features) (x : Node) : Bool :=
  match check entry f x with | .error .syntaxError => true | _ => false

theorem success : checkOK entry f x = true ↔ check entry f x = .ok () := by
  unfold checkOK
  cases check entry f x with
  | ok u => cases u; simp [Except.isOk,Except.toBool]
  | error => simp [Except.isOk,Except.toBool]

theorem failure : checkFailed entry f x = true ↔
    check entry f x = .error .syntaxError := by
  unfold checkFailed
  cases check entry f x with
  | ok => simp
  | error err => cases err <;> simp

private theorem not_found {xs : List Node} {test : Node → Bool}
    (all : ∀ t, t ∈ xs ↔ Parsed entry f src t) (no : xs.find? test = none)
    (ok : Parsed entry f src t) : ¬test t = true :=
  List.find?_eq_none.mp no t ((all t).mpr ok)

/-- First determine whether there are distinct shapes. Only then do the
ordinary static checks on alternatives. No regexp parse or translation
of the source is required to classify the syntactic alternatives. -/
def classifyList (entry : Entry) (f : Features) (src : Source)
    (xs : List Node) (all : ∀ t, t ∈ xs ↔ Parsed entry f src t) : Classification entry f src :=
  match xs with
  | [] => .absent (fun t h => by cases (all t).mpr h)
  | x :: tail =>
    let ys := x :: tail
    have syn : LexicalAudit.syntactic entry.goal = true := by cases entry <;> rfl
    have px := (all x).mp (.head _)
    match more : ys.find? (fun y => !(shape x).same (shape y)) with
    | none => .unique x px (by
        intro u pu
        apply (shape_iff syn px.text pu.text).mp
        apply (Shape.same_iff ..).mp
        have no := List.find?_eq_none.mp more u ((all u).mpr pu)
        simpa using no)
    | some y =>
      have py := (all y).mp (List.mem_of_find?_eq_some more)
      have neq : shape x ≠ shape y := by
        intro eq
        have h := List.find?_some more
        simp [(Shape.same_iff ..).mpr eq] at h
      match yes : ys.find? (checkOK entry f) with
      | none => .multiple x y px py neq (by
          rintro ⟨t,u,pt,_,h,_⟩
          exact not_found all yes pt (success.mpr h))
      | some t =>
        match bad : ys.find? (checkFailed entry f) with
        | none => .multiple x y px py neq (by
            rintro ⟨t,u,_,pu,_,h⟩
            exact not_found all bad pu (failure.mpr h))
        | some u =>
          have pt := (all t).mp (List.mem_of_find?_eq_some yes)
          have pu := (all u).mp (List.mem_of_find?_eq_some bad)
          have ok := success.mp (List.find?_some yes)
          have err := failure.mp (List.find?_some bad)
          .conflict t u pt pu (by
            intro h
            rw [(shape_iff syn pt.text pu.text).mp h,err] at ok
            contradiction) ok err

def classify (entry : Entry) (f : Features) (src : Source) (fuel := 200000) :=
  let all := alternatives entry f src fuel
  classifyList entry f src all.val all.property

def Classification.decideConflict (result : Classification entry f src) :
    Decidable (StaticConflict entry f src) :=
  match result with
  | .absent empty => .isFalse fun ⟨_,_,a,_⟩ => empty _ a
  | .unique _ _ only => .isFalse (by
      rintro ⟨x,y,a,b,h,k⟩
      rw [(only x a).symm.trans (only y b),k] at h
      contradiction)
  | .multiple _ _ _ _ _ no => .isFalse no
  | .conflict x y a b _ h k => .isTrue ⟨x,y,a,b,h,k⟩

def Classification.decideAmbiguity (result : Classification entry f src) :
    Decidable (Ambiguous entry f src) :=
  match result with
  | .absent empty => .isFalse fun ⟨_,_,a,_⟩ => empty _ a
  | .unique _ _ only => .isFalse (by
      rintro ⟨x,y,a,b,h⟩
      exact h (congrArg shape ((only x a).symm.trans (only y b))))
  | .multiple x y a b ne _ | .conflict x y a b ne _ _ => .isTrue ⟨x,y,a,b,ne⟩

end Ecma262.Runtime.SourceAgreement
