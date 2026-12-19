module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Event

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators.Select
open Grammar Layouts Chains

def args := [Argument.pass .In,.pass .Yield,.pass .Await]
def conditional := Atom.call .ConditionalExpression args
def yieldCall := Atom.call .YieldExpression [.pass .In,.pass .Await]
def arrow := Atom.call .ArrowFunction args
def asyncArrow := Atom.call .AsyncArrowFunction args
def lhs := Atom.call .LeftHandSideExpression Holes.args
def rhs := Atom.call .AssignmentExpression args
def compoundOp := Atom.call .AssignmentOperator []
def explicit : List Word := [[61],[38,38,61],[124,124,61],[63,63,61]]

def ordinary (op : Atom) := [lhs,op,rhs]

def decode (n : Nat) : Option (Stream × Token) → List Atom × List Nat
  | none => ([conditional],[n])
  | some (pre,t) =>
    let word := spellingOf t
    if word = [63] then ([conditional],[n])
    else if word = arrowWord then ([if whole pre then arrow else asyncArrow],[n])
    else
      let op := if explicit.contains word then Atom.word word else compoundOp
      (ordinary op,[pre.length,1,n-pre.length-1])

inductive Result (env : Env) (ts : Stream) : List Atom × List Nat → Prop
  | yieldHead : Yielding env ts → Result env ts ([yieldCall],[ts.length])
  | other : ¬Yielding env ts → First (env .Await) ts e → Result env ts (decode ts.length e)

theorem Result.unique (p : Result env ts x) (q : Result env ts y) : x = y := by
  cases p with
  | yieldHead h =>
    cases q with
    | yieldHead => rfl
    | other no => contradiction
  | other no first =>
    cases q with
    | yieldHead => contradiction
    | other _ next => cases first.unique next;rfl

private def gate (r : Rule) :=
  r.conditions.contains (.Yield,true) || (forms r.rhs).all fun row =>
    match row with
    | [.call .YieldExpression _] => false
    | _ => true

private theorem enabled (p : Licensed c .AssignmentExpression env ts rest
    [.production .YieldExpression part e children]) : env .Yield = true := by
  have checked : (productions c .AssignmentExpression).all gate = true := rfl
  obtain ⟨r,m,en,_,d,eq⟩ := p
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked _ m) with yes|no
  · exact en _ _ (List.contains_iff_mem.mp yes)
  obtain ⟨_,mem,h⟩ := fits d (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule rfl m)).1
  rw [eq] at h
  have bad := List.all_eq_true.mp no _ mem
  cases h with
  | call _ _ tail =>
    cases tail
    contradiction

private theorem yielded (on : env .Yield = true)
    (p : Licensed c .YieldExpression childEnv ts rest xs) : Yielding env ts := by
  obtain ⟨_,m,h⟩ := layout rfl p
  let value := Atom.call .AssignmentExpression [.pass .In,.on .Yield,.pass .Await]
  change _ ∈ [[Atom.word generatorWord],[.word generatorWord,value],
    [.word generatorWord,.word [42],value]] at m
  rw [←p.span]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨t,_,rfl,word,tail⟩ := Holes.stripWord h
    cases tail
    exact ⟨on,t,[],rfl,word,by intros;contradiction⟩
  · obtain ⟨t,_,rfl,word,body⟩ := Holes.stripWord h
    unfold value at body
    cases body with
    | call _ lic tail =>
      cases tail
      obtain ⟨u,us,rfl,no⟩ := noArrow lic
      refine ⟨on,t,u :: us,by simp [Node.span],word,?_⟩
      intro v vs eq
      cases eq
      exact no
  · obtain ⟨t,_,rfl,word,body⟩ := Holes.stripWord h
    obtain ⟨u,_,rfl,star,tail⟩ := Holes.stripWord body
    refine ⟨on,_,_,rfl,word,?_⟩
    intro v vs eq
    cases eq
    unfold spellingOf
    rw [star];decide

theorem yieldResult (p : Licensed c .AssignmentExpression env ts rest xs)
    (h : Fits c env [yieldCall] xs) : Result env ts ([yieldCall],xs.map width) := by
  cases h with
  | call _ lic tail =>
    cases tail
    have e := p.span
    simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at e
    cases e
    exact .yieldHead (yielded (enabled p) lic)


theorem conditionalResult (p : Licensed c .ConditionalExpression (bindArgs c env args) ts rest xs) :
    Result env ts ([conditional],[ts.length]) := by
  obtain ⟨_,m,h⟩ := layout rfl p
  let short := Atom.call .ShortCircuitExpression args
  change _ ∈ [[short],[short,.word [63],.call .AssignmentExpression [.on .In,.pass .Yield,.pass .Await],
    .word [58],rhs]] at m
  rw [←p.span]
  unfold short at m
  rcases List.mem_cons.mp m with rfl|m
  · cases h with
    | call _ lic tail =>
      cases tail
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      have ready := free lic (w := env .Await) (by decide) ⟨by intros;contradiction,by intro;rfl⟩
        rfl rfl (by decide)
      have good := normal lic (by decide)
      have plain : Normal env _ := good
      exact .other (e := none) plain.ordinary ready.clear
  · cases List.mem_singleton.mp m
    cases h with
    | @call _ _ pre _ _ _ _ _ lic more =>
      obtain ⟨t,ys,rfl,word,_⟩ := Holes.stripWord more
      have ready := free lic (w := env .Await) (by decide) ⟨by intros;contradiction,by intro;rfl⟩
        rfl rfl (by decide)
      have good := normal lic (by decide)
      have plain : Normal env pre := good
      have ne : pre ≠ [] := by
        rintro rfl
        have bad := nullable lic
        contradiction
      have early := event ready word rfl (ys.flatMap Node.span)
      have ok := Result.other (plain.append ne _).ordinary early
      simp only [decode,spellingOf,word,ite_true] at ok
      exact ok

end Ecma262.Runtime.SourceAgreement.Localization.Operators.Select
