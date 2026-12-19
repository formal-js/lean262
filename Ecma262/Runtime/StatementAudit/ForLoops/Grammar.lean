module

public import Ecma262.Runtime.StatementAudit.Vars
public import Ecma262.Runtime.ForOfAudit
public import Ecma262.Runtime.LoopAudit.Assembly

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar SourceCode ScriptSyntax LoopAudit
open ForOfAudit (Mode Lhs)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {c cfg : Config} {ts us : Grammar.Stream}
  {ρ σ : Env} {xs ys : List Node} {k nt : NT} {x y n : Node} {s : Site}
  {path : List Nat} {ps : List Piece} {p : Piece} {ss : List Slot} {legacy : Bool}

open ASI SourceAgreement.Localization Layouts

/-- Keep the production/lexical distinction as well as the actual
punctuation. A supplemental AssignmentPattern occupies the corresponding
left-hand-side slot of the primary for-in/of production. -/
def position : Node → Option Slot
  | .production nt .. => some (ForOfAudit.role (.call nt))
  | .terminal ts => some (.word (spelling ts))
  | .token .. => none

def project : Atom → Option Slot
  | .word w => some (.word w)
  | .call nt _ => some (ForOfAudit.role (.call nt))
  | _ => none

private theorem fit (p : Fits c ρ row xs) : xs.map position = row.map project := by
  induction p with
  | done => rfl
  | word _ _ ih => simp [position,project,spelling,ih]
  | token _ ih => simp [position,project,ih]
  | call _ _ _ ih => simp [position,project,ih]

theorem mapChildren {xs ys : List Node} (p : RefinesChildren c xs ys) : xs.map position = ys.map position := by
  cases p with
  | nil => rfl
  | cons h more =>
    rw [List.map_cons,List.map_cons,mapChildren more]
    cases h <;> rfl

theorem restored (xs : List Node) (marks : List Bool) :
    (LegacyAudit.restored marks xs).map position = xs.map position := by
  induction xs generalizing marks with
  | nil => rfl
  | cons x xs ih =>
    simp only [LegacyAudit.restored,List.map_cons,ih]
    cases x <;> rfl

private theorem replacement (parse : Parse c .AssignmentPattern args ts)
    (sub : Refines c (root parse) n) : position n = some (.call .LeftHandSideExpression) := by
  cases parse with
  | call _ _ _ _ done =>
    cases done
    change Refines _ (.production .AssignmentPattern _ _ _) _ at sub
    have same : ∀ {a b}, Refines c a b → position a = position b := by intro a b h; cases h <;> rfl
    exact (same sub).symm

private theorem refined (p : Refines c (.production k ts ρ xs) n)
    (kind : k = .ForStatement ∨ k = .ForInOfStatement) :
    ∃ ys, n = .production k ts ρ ys ∧ xs.map position = ys.map position := by
  cases p with
  | unchanged => exact ⟨_,rfl,rfl⟩
  | production below => exact ⟨_,rfl,mapChildren below⟩
  | assignment cover sym ctx parse sub more =>
    refine ⟨_,rfl,?_⟩
    rw [List.map_append,List.map_append,List.map_cons,List.map_cons,mapChildren more]
    have pre : position cover = some (.call .LeftHandSideExpression) := by
      cases cover <;> try contradiction
      · have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ctx).1).2
        contradiction
      · cases sym;rfl
    rw [pre,replacement parse sub]
  | _ => simp at kind

theorem row (p : Origin c (.production k ts ρ xs))
    (kind : k = .ForStatement ∨ k = .ForInOfStatement) :
    xs.map position ∈ (rows c k).map (List.map project) := by
  obtain ⟨u,rest,ns,z,marks,lic,step,eq⟩ := p.invert
  obtain ⟨row,mem,f⟩ := layout (by rcases kind with rfl|rfl <;> rfl) lic
  obtain ⟨_,rfl,slots⟩ := refined step kind
  rw [LegacyAudit.production] at eq
  cases eq
  rw [restored,←slots,fit f]
  exact List.mem_map_of_mem mem

def flagsList := [false,true]

private def classicRows :=
  [Header.expression false,.expression true,.variables,.lexical].flatMap fun h =>
    flagsList.flatMap fun check => flagsList.map fun inc => (forSlots h check inc).map some

theorem classicShape (p : Origin c (.production .ForStatement ts ρ xs)) :
    ∃ head test inc, xs.map position = (forSlots head test inc).map some := by
  have m := row p (.inl rfl)
  change _ ∈ classicRows at m
  obtain ⟨h,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨check,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨inc,_,eq⟩ := List.mem_map.mp m
  exact ⟨h,check,inc,eq.symm⟩

private def ordinaryRows :=
  [Mode.keys,.values,.asyncValues].flatMap fun mode =>
    [ForOfAudit.Origin.assignment,.variable,.lexical].map fun form =>
      (ForOfAudit.slots mode form).map some

theorem enumerationShape (p : Origin c (.production .ForInOfStatement ts ρ xs)) :
    (∃ mode form, xs.map position = (ForOfAudit.slots mode form).map some) ∨
    (c.annexB = true ∧ c.strict = false ∧ xs.map position = ForOfAudit.initialized.map some) := by
  have m := row p (.inr rfl)
  have eq : (rows c .ForInOfStatement).map (List.map project) = ordinaryRows ++
      (if c.annexB && !c.strict then [ForOfAudit.initialized.map some] else []) := by
    cases c with
    | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl
  rw [eq] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨mode,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨form,_,h⟩ := List.mem_map.mp m
    exact .inl ⟨mode,form,h.symm⟩
  · split at m
    · rename_i active
      obtain ⟨on,sloppy⟩ := Bool.and_eq_true_iff.mp active
      exact .inr ⟨on,(Bool.not_eq_true' _).mp sloppy,List.mem_singleton.mp m⟩
    · contradiction

end Ecma262.Runtime.StatementAudit.ForLoops
