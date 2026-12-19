module

public import Ecma262.Runtime.StatementAudit.LabelledPlain

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {n x y : Node} {s : Site} {k : NT} {c : Config}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}

namespace Hoistable

def emptyCode : List Node → Bool
  | [.production .FunctionStatementList _ _ []] => true
  | _ => false

theorem emptyCode_iff : emptyCode xs = true ↔
    ∃ t env, xs = [.production .FunctionStatementList t env []] := by
  constructor
  · intro h
    unfold emptyCode at h
    split at h <;> first | contradiction | exact ⟨_,_,rfl⟩
  · rintro ⟨_,_,rfl⟩
    rfl

/-- The grammar of FormalParameters leaves only identifier bindings,
possibly ending in a rest binding, when both subtree kinds are absent. -/
def checkParts (parameters : Node) (code : List Node) :=
  (!parameters.contains .BindingPattern && !parameters.contains .Initializer) && emptyCode code

/-- Inspect the named declaration alternatives only. Async and generator
declarations each have one wrapper around their FunctionBody. -/
def simpleTree : Node → Bool
  | .production .FunctionDeclaration _ _
      [_,.production .BindingIdentifier ..,_,params,_,_,.production .FunctionBody _ _ code,_]
  | .production .GeneratorDeclaration _ _
      [_,_,.production .BindingIdentifier ..,_,params,_,_,
        .production .GeneratorBody _ _ [.production .FunctionBody _ _ code],_]
  | .production .AsyncFunctionDeclaration _ _
      [_,_,.production .BindingIdentifier ..,_,params,_,_,
        .production .AsyncFunctionBody _ _ [.production .FunctionBody _ _ code],_]
  | .production .AsyncGeneratorDeclaration _ _
      [_,_,_,.production .BindingIdentifier ..,_,params,_,_,
        .production .AsyncGeneratorBody _ _ [.production .FunctionBody _ _ code],_] =>
    checkParts params code
  | _ => false

theorem inspect_form (d : Form) : simpleTree d.node = checkParts d.parameters d.code.children := by
  unfold Form.node Form.args Form.kind Form.body Form.bodyFrame
  cases a : d.async <;> cases g : d.generator <;> rfl

theorem test_form (d : Form) : simpleTree d.node = true ↔
    d.parameters.contains .BindingPattern = false ∧ d.parameters.contains .Initializer = false ∧
    ∃ t env, d.code.children = [.production .FunctionStatementList t env []] := by
  rw [inspect_form]
  simp only [checkParts,Bool.and_eq_true_iff,Bool.not_eq_true',emptyCode_iff,and_assoc]

theorem plain_of_shape (form : ∃ d : Form, x = d.node ∧ d.Good) (test : simpleTree x = true) :
    Plain x := by
  obtain ⟨d,rfl,_⟩ := form
  exact ⟨d,rfl,(test_form d).mp test⟩

theorem Plain.test (plain : Plain x) : simpleTree x = true := by
  obtain ⟨d,rfl,parts⟩ := plain
  exact (test_form d).mpr parts

theorem plain_core (req : Request r n y s k) (kind : k ∈ kinds)
    (test : simpleTree s.tree = true) : Plain s.tree :=
  plain_of_shape (shape req kind) test

theorem simple_iff (req : Request r n y s k) (kind : k ∈ kinds) :
    simpleTree s.tree = true ↔ Plain s.tree :=
  ⟨plain_core req kind,Plain.test⟩

theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds) (test : simpleTree s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  local_plain ok req kind (plain_core req kind test)

end Hoistable

namespace Labelled

/-- Each label contributes the LabelledItem and, unless this is the
last label, a Statement wrapper. Only the ordinary FunctionDeclaration
alternative can terminate a labelled declaration. -/
def simpleTree : Node → Bool
  | .production .LabelledStatement _ _ [_,_,.production .LabelledItem _ _
      [leaf@(.production .FunctionDeclaration ..)]] => Hoistable.simpleTree leaf
  | .production .LabelledStatement _ _ [_,_,.production .LabelledItem _ _
      [.production .Statement _ _ [inner]]] => simpleTree inner
  | _ => false

private theorem tag {z : Node} (test : simpleTree z = true) :
    z.symbol = some .LabelledStatement := by
  rw [simpleTree.eq_def] at test
  split at test <;> first | contradiction | rfl

theorem plain_of_origin {ts : Grammar.Stream} {ρ : Env} {xs : List Node} (origin : Origin c (.production .LabelledStatement ts ρ xs))
    (test : simpleTree (.production .LabelledStatement ts ρ xs) = true) :
    Plain (.production .LabelledStatement ts ρ xs) := by
  obtain ⟨kind,idNode,body,layout,named⟩ := generated origin
  cases kind with
  | declaration =>
    obtain ⟨_,_,_,rfl,actual,off⟩ := named
    refine .function layout (Hoistable.plain_of_shape (Hoistable.from_origin actual off (by decide)) ?_)
    cases layout
    exact test
  | statement =>
    cases target named with
    | final stop =>
      obtain ⟨_,_,nt,u,v,ns,rfl,other⟩ := stop
      cases layout
      change simpleTree (.production nt u v ns) = true at test
      exact False.elim (other (Option.some.inj (tag test)))
    | more _ actual =>
      refine .more layout (plain_of_origin actual ?_)
      cases layout
      exact test
termination_by sizeOf (Node.production .LabelledStatement ts ρ xs)
decreasing_by exact smaller layout

theorem plain_core (req : Request r n y s k) (kind : k = .LabelledStatement)
    (test : simpleTree s.tree = true) : Plain s.tree := by
  subst k
  obtain ⟨_,_,_,eq⟩ := req.production
  have origin := req.original
  rw [eq] at origin test ⊢
  exact plain_of_origin origin test

theorem Plain.test (p : Plain x) : simpleTree x = true := by
  induction p with
  | function layout last => cases layout; exact last.test
  | more layout _ ih => cases layout; exact ih

theorem simple_iff (req : Request r n y s k) (kind : k = .LabelledStatement) :
    simpleTree s.tree = true ↔ Plain s.tree :=
  ⟨plain_core req kind,Plain.test⟩

theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .LabelledStatement) (test : simpleTree s.tree = true) :
    Local r opts (config r (base r) n) y s := by
  subst k
  exact local_plain ok req (plain_core req rfl test)

end Labelled

end Ecma262.Runtime.StatementAudit
