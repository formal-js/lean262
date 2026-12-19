module

public import Ecma262.Runtime.DynamicEarlyAuditShape
public import Ecma262.Runtime.DynamicEarlyAuditDetach
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace RoleMap

/-- Recover the role of each augmented token directly from its raw
parse tree. A lexical token contributes exactly one role, independently
of its character count or internal derivation. -/
def onTree (parent : SemicolonRole) (n : Node) : List SemicolonRole :=
  n.fold (α := SemicolonRole → List SemicolonRole) (fun x below outer =>
    match x with
    | .terminal ts => List.replicate ts.length outer
    | .token .. => [outer]
    | .production nt .. => below.flatMap fun f => f (childRole outer nt)) parent

theorem production (parent : SemicolonRole) (nt : NT) (ts : Grammar.Stream)
    (ρ : Env) (xs : List Node) :
    onTree parent (.production nt ts ρ xs) = xs.flatMap (onTree (childRole parent nt)) := by
  unfold onTree
  rw [Node.fold,Supplemental.fold_children]
  simp only [List.flatMap_map]

theorem forest (d : Derivation c g ρ atoms ts rest) (parent : SemicolonRole) :
    roles parent d = d.forest.flatMap (onTree parent) := by
  induction d generalizing parent with
  | done => rfl
  | chars _ _ ih => simp [roles,Derivation.forest,ih,onTree,Node.fold,input]
  | word _ _ ih | char _ _ ih | token _ _ _ ih => exact congrArg (parent :: ·) (ih parent)
  | noLT _ _ ih | look _ _ ih | skip _ ih | take _ ih => exact ih parent
  | call _ _ _ _ _ sub ih =>
    simp only [roles,Derivation.forest,List.flatMap_cons,production,sub,ih]

theorem parsed (d : Parse c nt args ts) (parent : SemicolonRole) :
    roles parent d = onTree parent (root d) := by
  cases d with
  | call _ _ sub _ tail =>
    cases tail
    simp only [root,roles,production,forest sub,List.append_nil]

private theorem identifier (d : Derivation c (productions c) ρ [.token .IdentifierName []] ts rest) :
    roles .other d = [.other] := by
  cases d with
  | token _ last => cases last; rfl

private theorem binding (p : Licensed c .BindingIdentifier ρ ts rest xs) :
    onTree .other (.production .BindingIdentifier ts ρ xs) = [.other] := by
  obtain ⟨r,mem,_,_,d,rfl⟩ := p
  rw [production,← forest]
  change r ∈ rulesBindingIdentifier at mem
  simp only [rulesBindingIdentifier,List.mem_cons,List.not_mem_nil,or_false] at mem
  generalize eq : ts ++ rest = tokens at d
  rcases mem with rfl|rfl|rfl
  · cases d with
    | call rule _ sub _ last =>
      cases last
      cases List.mem_singleton.mp rule
      simpa only [roles,childRole,List.append_nil] using identifier sub
  all_goals cases d with | word _ last => cases last; rfl

theorem before {c : Config} {k : DynamicKind} {out : Grammar.Stream} {xs : List Node}
    (s : RawShape c k out xs) :
    s.before.flatMap (onTree .other) =
      List.replicate (s.before.flatMap Node.span).length .other := by
  suffices ∀ {head : List Node} {rest : Grammar.Stream}, StartNodes c k head rest →
      (head ++ [Node.terminal [s.left]]).flatMap (onTree .other) =
      List.replicate ((head ++ [Node.terminal [s.left]]).flatMap Node.span).length .other
    from this s.start
  intro head rest start
  cases start with
  | omitted keys => cases keys <;> rfl
  | named keys lic =>
    obtain ⟨w,rfl,_⟩ := ForSites.name lic
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,binding lic]
    cases keys <;> rfl

end RoleMap

variable {c : Config} {k : DynamicKind} {out : Grammar.Stream}

/-- Detaching the parameter list and body leaves all semicolon
roles intact, even those deep in nested functions. All the intervening
punctuation, the function name and the head words have role other. -/
theorem RawShape.split_roles {d : Parse c k.expressionGoal [] out}
    (s : RawShape c k out (root d).children) :
    ∃ p : Parse c .FormalParameters k.parameterFlags s.params,
    ∃ b : Parse c k.bodyGoal k.bodyFlags s.body,
      roles .other d = List.replicate (s.before.flatMap Node.span).length .other ++
        (roles .other p ++ .other :: .other :: (roles .other b ++ [.other])) := by
  obtain ⟨p,ep⟩ := Delimiter.standalone (args := k.parameterFlags) rfl s.parameter
    (.inl s.rightWord)
  obtain ⟨b,eb⟩ := Delimiter.standalone (args := k.bodyFlags) (by cases k <;> rfl) s.code
    (.inr s.closeWord)
  change root p = s.p at ep
  change root b = s.b at eb
  have head : childRole .other k.expressionGoal = .other := by cases k <;> rfl
  refine ⟨p,b,?_⟩
  rw [RoleMap.parsed p,RoleMap.parsed b,ep,eb]
  have full : roles .other d = (root d).children.flatMap (RoleMap.onTree .other) := by
    rw [RoleMap.parsed d]
    conv => lhs; rw [rawRoot d,RoleMap.production,head]
  rw [full]
  conv => lhs; rw [s.shape,List.flatMap_append,RoleMap.before,List.flatMap_cons]
  simp only [RawShape.middle,RawShape.after,List.cons_append,List.nil_append,
    List.flatMap_cons,List.flatMap_nil]
  rfl

theorem fragment_roles (d : Parse c k.expressionGoal [] out) :
    let s := rawShape d
    ∃ p : Parse c .FormalParameters k.parameterFlags s.params,
    ∃ b : Parse c k.bodyGoal k.bodyFlags s.body,
      roles .other d = List.replicate (s.before.flatMap Node.span).length .other ++
        (roles .other p ++ .other :: .other :: (roles .other b ++ [.other])) :=
  (rawShape d).split_roles (d := d)

end Ecma262.Runtime.DynamicEarlyAudit
