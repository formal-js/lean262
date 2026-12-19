module

public import Ecma262.Runtime.StatementAudit.LabelledSites
public import Ecma262.Runtime.StatementAudit.Hoistable.Operands

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Labelled
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open LabelAudit
variable {kind : LabelAudit.Kind} {tree idNode body : Node}
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

open Declarations LegacyAudit

/-- Follow only nested labels, including the Statement wrapper
between each LabelledItem and the next LabelledStatement. -/
inductive Route (root : Node) (start : List Nat) : Node → List Nat → Prop
  | first : Route root start root start
  | next {child : Node} (parent : Route root start node addr)
      (layout : LabelAudit.Layout .statement node label (.production .Statement w env [child]))
      (tag : child.symbol = some .LabelledStatement) :
      Route root start child (0::0::2::addr)

def Final (x : Node) : Prop :=
  ∃ ts ρ nt us σ xs, x = .production .Statement ts ρ [.production nt us σ xs] ∧
    nt ≠ .LabelledStatement

def Known (x : Node) :=
  ∃ sc, scopes x = .ok sc ∧ ∀ d ∈ sc.top.variables, Pass (boundNames d)

def ScopeAt : LabelAudit.Kind → Node → Prop
  | .statement, x => Known x
  | .declaration, x => Pass (boundNames x)

def Compiled (r : Realm) (opts : Options) (n : Node) (x : Node) (path : List Nat)
    (names : List JSString) : Prop :=
  ∃ part : ScriptBody, LoopAudit.compile r opts x path (config r (base r) n) false = .ok (.body part) ∧
    part.lexical = [] ∧ part.variables.flatMap IR.VarDecl.names = names ∧
    part.freeBreak = false ∧ part.freeContinue = false ∧ part.usingDecl = false

/-- Only the final unlabelled statement or the operands of the last
function are inputs. Each intermediate label and Statement is compiled
by the correspondence proof. -/
def Demand (r : Realm) (opts : Options) (n : Node) (kind : LabelAudit.Kind)
    (body : Node) (path : List Nat) : Prop :=
  match kind with
  | .statement => Final body → ∀ sc names, scopes body = .ok sc →
      namesOf sc.top.variables = .ok names → Compiled r opts n body path names
  | .declaration => Hoistable.OperandChildren r opts n path body

def Ready (r : Realm) (opts : Options) (n _y : Node) (s : Site) (_k : NT) : Prop :=
  ∀ x path, Route s.tree s.path x path → ∀ kind idNode body,
    LabelAudit.Layout kind x idNode body → Named (base r) kind body →
    Visit n (0::2::path) body → kind.allowed (effective r (config r (base r) n)) = true →
    Demand r opts n kind body (0::2::path)

theorem statement_scope (layout : LabelAudit.Layout .statement tree idNode body) :
    scopes tree = (do let sc ← scopes body; return ⟨sc.normal.onlyVars,sc.top.onlyVars⟩) := by
  cases layout
  rfl

theorem function_scope (layout : LabelAudit.Layout .declaration tree idNode body) :
    scopes tree = .ok ⟨.decl body body,{variables := [body]}⟩ := by
  cases layout
  rfl

theorem child_scope (layout : LabelAudit.Layout kind tree idNode body) (known : Known tree) :
    ScopeAt kind body := by
  obtain ⟨sc,h,pass⟩ := known
  cases kind
  · rw [statement_scope layout] at h
    cases eq : scopes body with
    | error => rw [eq] at h;contradiction
    | ok v => rw [eq] at h; cases h; exact ⟨v,eq,pass⟩
  · rw [function_scope layout] at h
    cases h
    exact pass _ (.head _)

theorem known_names (p : Known tree) :
    ∃ sc names, scopes tree = .ok sc ∧ namesOf sc.top.variables = .ok names := by
  obtain ⟨sc,h,pass⟩ := p
  obtain ⟨groups,eq⟩ := pass_map.mpr pass
  refine ⟨sc,groups.flatten,h,?_⟩
  unfold namesOf
  rw [eq]
  rfl

theorem smaller (layout : LabelAudit.Layout .statement tree idNode
    (.production .Statement ts ρ [.production .LabelledStatement us σ xs])) :
    sizeOf (Node.production .LabelledStatement us σ xs) < sizeOf tree := by
  cases layout
  simp
  omega

end Ecma262.Runtime.StatementAudit.Labelled
