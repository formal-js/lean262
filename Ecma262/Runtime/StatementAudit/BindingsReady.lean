module

public import Ecma262.Runtime.StatementAudit.BindingsGrammar
public import Ecma262.Runtime.StatementAudit.Hoistable.Identifier

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Bindings
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open DeclarationAudit (listNT entryNT Entries names)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

open AnnexC StrictMode

/-- Descend through the declaration and list grammar only. The paths
stop at binding patterns and at the expression inside each initializer. -/
inductive Route (root : Node) (start : List Nat) : Node → List Nat → Prop
  | self : Route root start root start
  | child {nt : NT} {ts : Stream} {ρ : Env} {xs : List Node} {path : List Nat} {x : Node}
      (above : Route root start (.production nt ts ρ xs) path) (wrapper : nt ∈ symbols)
      (index : xs[i]? = some x) : Route root start x (i::path)

def Demand (r : Realm) (opts : Options) (cfg : Config) (x : Node) (site : List Nat) : Prop :=
  match x.symbol with
  | some .AssignmentExpression =>
    ∃ e, DeclarationAudit.compile r opts cfg site x = .ok (.expr e)
  | some .BindingPattern =>
    ∃ p, boundNames x = .ok p.names ∧
      DeclarationAudit.compile r opts cfg site x = .ok (.pattern (.binding p))
  | _ => True

def Ready (r : Realm) (opts : Options) (n _y : Node) (s : Site) (_k : NT) : Prop :=
  ∀ x path, Route s.tree s.path x path → Demand r opts (config r (base r) n) x path

structure Visit (r : Realm) (opts : Options) (n : Node) (s : Site) (x : Node) (path : List Nat) : Prop where
  found : occurrence n path.reverse = some x
  inherited : Inherit n path x
  route : Route s.tree s.path x path
  ready : ∀ x path, Route s.tree s.path x path → Demand r opts (config r (base r) n) x path

theorem start (req : Request r n y s k) (ready : Ready r opts n y s k) :
    Visit r opts n s s.tree s.path :=
  ⟨req.occurrence,req.inheritance,.self,ready⟩

theorem Visit.down (parent : Visit r opts n s (.production nt ts ρ xs) path)
    (kind : nt ∈ symbols) (seen : xs[i]? = some x) : Visit r opts n s x (i::path) := by
  refine ⟨by rw [List.reverse_cons];exact occurrence_child parent.found seen,?_,
    .child parent.route kind seen,parent.ready⟩
  intro outer rest
  rw [List.reverse_cons,List.append_assoc,parent.inherited]
  simp only [List.singleton_append,atPath,Node.children,seen]
  simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases outer <;> cases x <;> rfl

theorem Visit.checked (atSite : Visit r opts n s x path)
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (tag : x.symbol = some k)
    (kind : k ∈ [.BindingIdentifier,.VariableDeclaration,.LexicalDeclaration]) :
    DeclarationAudit.localCheck r opts (config r (base r) n) x = .ok () := by
  have modeAt : atPath (scriptIsStrict n) n path.reverse = some (scriptIsStrict n) := by
    have eq := atSite.inherited (scriptIsStrict n) []
    rw [List.append_nil] at eq
    rw [eq,atPath,mode,tag]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl <;> cases scriptIsStrict n <;> rfl
  have localOk := (local_checked ok atSite.found modeAt).1
  unfold DeclarationAudit.localCheck config base
  simp only [Bool.or_self]
  exact localOk

theorem identifier
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (atSite : Visit r opts n s (.production .BindingIdentifier ts ρ xs) path)
    (bound : boundNames (.production .BindingIdentifier ts ρ xs) = .ok ns) :
    ∃ name, ns = [name] ∧ DeclarationAudit.compile r opts (config r (base r) n) path
       (.production .BindingIdentifier ts ρ xs) = .ok (.name name) := by
  obtain ⟨name,rfl,value⟩ := Hoistable.id_same ok.parsed atSite.found rfl bound
  have valid := atSite.checked ok (k := .BindingIdentifier) rfl (by decide)
  have checked : validIdentifier (scriptIsStrict n) false
      (.production .BindingIdentifier ts ρ xs) = true := by
    simp only [DeclarationAudit.localCheck,validStatementNode,config,base,Node.symbol,
      Bool.or_false,Bool.false_or] at valid
    split at valid
    · assumption
    · contradiction
  exact ⟨name,rfl,DeclarationAudit.compile_id (by simpa [config,base] using checked) checked value⟩

theorem initializer
    (p : Retained c .Initializer (.production .Initializer ts ρ xs))
    (atSite : Visit r opts n s (.production .Initializer ts ρ xs) path) :
    ∃ e, DeclarationAudit.compile r opts (config r (base r) n) path
      (.production .Initializer ts ρ xs) = .ok (.expr e) := by
  obtain ⟨row,m,h⟩ := projected p (by decide)
  change row ∈ [_] at m
  obtain rfl := List.mem_singleton.mp m
  cases h with
  | word w a =>
    cases a with
    | call _ z =>
      cases z
      have child := atSite.down (i := 1) (by decide) rfl
      obtain ⟨e,rhs⟩ := child.ready _ _ child.route
      exact ⟨e,DeclarationAudit.compile_initializer rhs⟩

end Ecma262.Runtime.StatementAudit.Bindings
