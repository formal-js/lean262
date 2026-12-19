module

public import Ecma262.Runtime.StatementAudit.Vars
public import Ecma262.Runtime.StatementAudit.BindingsReady
public import Ecma262.Runtime.TryAudit

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Exceptions
open Grammar ScriptSyntax LoopAudit SourceCode SourceAgreement.Localization Layouts
open Bindings (Retained Row)
open AnnexC StrictMode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us : Stream} {ρ σ : Env} {xs ys : List Node} {path : List Nat}

def wrappers : List NT := [.TryStatement,.Catch,.Finally,.CatchParameter]

theorem projected (p : Retained c nt (.production nt ts ρ xs)) (kind : nt ∈ .Block :: wrappers) :
    ∃ row ∈ rows c nt, Row c row xs := by
  generalize he : Node.production nt ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic nt := by
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨row,m,h⟩ := layout syn lic
    refine ⟨row,m,?_⟩
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at he
      cases he
      exact Bindings.project h (unchanged _) _
    | production below =>
      rw [LegacyAudit.production] at he
      cases he
      exact Bindings.project h below _
    | assignment _ _ context =>
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => simp [wrappers] at kind

/-- Reach just the blocks of this try statement and the direct catch
binding. No other blocks or binding patterns in the script are visited. -/
inductive Route (root : Node) (start : List Nat) : Node → List Nat → Prop
  | self : Route root start root start
  | child {nt : NT} {ts : Stream} {ρ : Env} {xs : List Node} {path : List Nat} {x : Node}
      (above : Route root start (.production nt ts ρ xs) path)
      (wrapper : nt ∈ wrappers) (index : xs[i]? = some x) : Route root start x (i::path)

def Block (r : Realm) (opts : Options) (cfg : Config) (x : Node) (path : List Nat) : Prop :=
  ∃ body names,
    compile r opts x path cfg false = .ok (.block body names) ∧
    lexicallyDeclaredNames x = .ok names ∧
    varDeclaredNames x = .ok (body.variables.flatMap IR.VarDecl.names) ∧
    body.freeBreak = false ∧ body.freeContinue = false

def Demand (r : Realm) (opts : Options) (cfg : Config) (x : Node) (path : List Nat) : Prop :=
  match x.symbol with
  | some .BindingPattern =>
    ∃ p, boundNames x = .ok p.names ∧
      compile r opts x path cfg false = .ok (.pattern (.binding p))
  | some .Block => Block r opts cfg x path
  | _ => True

/-- Obligations only for blocks and binding patterns with a source
occurrence and a retained derivation. The BindingIdentifier branch is
discharged from script acceptance alone. -/
def Ready (r : Realm) (opts : Options) (n _y : Node) (s : Site) (_k : NT) : Prop :=
  ∀ x path, Route s.tree s.path x path →
    occurrence n path.reverse = some x → Inherit n path x →
    ∀ nt, x.symbol = some nt → Retained (base r) nt x →
      Demand r opts (config r (base r) n) x path

structure Visit (r : Realm) (opts : Options) (n : Node) (s : Site) (x : Node) (path : List Nat) : Prop where
  found : occurrence n path.reverse = some x
  inherited : Inherit n path x
  route : Route s.tree s.path x path
  ready : Ready r opts n n s .TryStatement

theorem Visit.down (v : Visit r opts n s (.production nt ts ρ xs) path)
    (kind : nt ∈ wrappers) (seen : xs[i]? = some x) : Visit r opts n s x (i::path) := by
  refine ⟨by rw [List.reverse_cons];exact occurrence_child v.found seen,?_,
    .child v.route kind seen,v.ready⟩
  intro outer rest
  rw [List.reverse_cons,List.append_assoc,v.inherited]
  simp only [List.singleton_append,atPath,Node.children,seen]
  simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl <;> cases outer <;> cases x <;> rfl

theorem Visit.child (v : Visit r opts n s (.production nt ts ρ xs) path)
    (kind : nt ∈ wrappers) (seen : xs[i]? = some (.production k us σ ys))
    (p : Retained (base r) k (.production k us σ ys)) :
    Demand r opts (config r (base r) n) (.production k us σ ys) (i::path) := by
  have w := v.down kind seen
  exact v.ready _ _ w.route w.found w.inherited k rfl p

theorem Visit.catch_checked (v : Visit r opts n s (.production .Catch ts ρ xs) path)
    (ok : Accepted .script (sourceFeatures r opts) src n) :
    StatementErrors.checkCatch (r.browser || opts.legacyCatchVar)
      (.production .Catch ts ρ xs) = .ok () := by
  have curr : atPath (scriptIsStrict n) n path.reverse = some (scriptIsStrict n) := by
    have eq := v.inherited (scriptIsStrict n) []
    rw [List.append_nil] at eq
    rw [eq]; cases scriptIsStrict n <;> rfl
  exact (local_checked ok v.found curr).1

theorem Visit.identifier (v : Visit r opts n s (.production .BindingIdentifier ts ρ xs) path)
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (bound : boundNames (.production .BindingIdentifier ts ρ xs) = .ok ns) :
    ∃ name, ns = [name] ∧ compile r opts (.production .BindingIdentifier ts ρ xs)
      path (config r (base r) n) false = .ok (.name name) := by
  let site : Site := ⟨.production .BindingIdentifier ts ρ xs,path,false⟩
  have reached : Bindings.Visit r opts n site (.production .BindingIdentifier ts ρ xs) path := by
    refine ⟨v.found,v.inherited,.self,?_⟩
    intro x pos route
    change Bindings.Route (.production .BindingIdentifier ts ρ xs) path x pos at route
    induction route with
    | self => trivial
    | child parent wrapper _ _ =>
      suffices ∀ y' q, Bindings.Route (.production .BindingIdentifier ts ρ xs) path y' q →
          y' = .production .BindingIdentifier ts ρ xs by
        cases this _ _ parent
        contradiction
      intro y' q p
      induction p with
      | self => rfl
      | child _ m _ ih => cases ih; contradiction
  exact Bindings.identifier ok reached bound

end Ecma262.Runtime.StatementAudit.Exceptions
