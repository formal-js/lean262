module

public import Ecma262.Runtime.StatementAudit.LabelledReady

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

open Declarations

inductive Target (c : Config) : Node → Prop
  | final (stop : Final x₀) : Target c x₀
  | more {ts us : Stream} {ρ σ : Env} {xs : List Node}
      (edge : Edge c .Statement ρ .LabelledStatement σ)
      (origin : Origin c (.production .LabelledStatement us σ xs)) :
      Target c (.production .Statement ts ρ [.production .LabelledStatement us σ xs])

theorem target (p : Named c .statement body) : Target c body := by
  change Chain c (Origin c) .Statement body at p
  cases p with
  | base m => contradiction
  | @wrap _ _ nt _ _ _ _ _ edge inner =>
    by_cases h : nt = .LabelledStatement
    · subst nt
      cases inner with
      | wrap => contradiction
      | base _ origin => exact .more edge origin
    · exact .final ⟨_,_,_,_,_,_,rfl,h⟩

def Complete (r : Realm) (opts : Options) (n : Node) (x : Node) (path : List Nat) : Prop :=
  ∃ sc names, scopes x = .ok sc ∧ sc.top.lexicalSources = [] ∧
    namesOf sc.top.variables = .ok names ∧ Compiled r opts n x path names

def ChildNames : LabelAudit.Kind → Node → List JSString → Prop
  | .statement, x, ns => ∃ sc, scopes x = .ok sc ∧ namesOf sc.top.variables = .ok ns
  | .declaration, x, ns => boundNames x = .ok ns

theorem collect_names (layout : LabelAudit.Layout kind tree idNode body)
    (child : ChildNames kind body ns) :
    ∃ sc, scopes tree = .ok sc ∧ sc.top.lexicalSources = [] ∧
      namesOf sc.top.variables = .ok ns := by
  cases kind
  · obtain ⟨sc,h,names⟩ := child
    rw [statement_scope layout,h]
    exact ⟨_,rfl,rfl,names⟩
  · change boundNames body = .ok ns at child
    refine ⟨_,function_scope layout,rfl,?_⟩
    change namesOf [body] = _
    simp only [namesOf,List.mapM_cons,List.mapM_nil,child,Bind.bind,Except.bind,pure,Except.pure,
      List.flatten_cons,List.flatten_nil,List.append_nil]

theorem complete (layout : LabelAudit.Layout kind tree idNode body)
    (decoded : LabelAudit.decode (config r (base r) n) idNode = .ok name)
    (allowed : kind.allowed (effective r (config r (base r) n)) = true)
    (names : ChildNames kind body ns)
    (compiled : Compiled r opts n body (0::2::path) ns) :
    Complete r opts n tree path := by
  obtain ⟨sc,h,lex,vars⟩ := collect_names layout names
  obtain ⟨part,run,empty,declared,brk,cont,usingDecl⟩ := compiled
  refine ⟨sc,ns,h,lex,vars,(prepare kind part).withLabel name,?_,?_⟩
  · have sub : LabelAudit.Child r opts (config r (base r) n) path false body (.ok part) := run
    rw [layout.compile sub,LabelAudit.assemble,decoded]
    simp only [checkItem,allowed,ite_true]
    rfl
  · cases kind <;> exact ⟨empty,declared,brk,cont,usingDecl⟩

theorem compile_function (ok : Accepted .script (sourceFeatures r opts) src n)
    (named : Named (base r) .declaration body) (known : ScopeAt .declaration body)
    (visit : Visit n path body) (ready : Demand r opts n .declaration body path) :
    ∃ names, ChildNames .declaration body names ∧ Compiled r opts n body path names := by
  obtain ⟨_,_,_,rfl,origin,off⟩ := named
  obtain ⟨names,bound⟩ := known
  have children := Hoistable.children_of_operands ok visit.found visit.inherited ready
  obtain ⟨id,part,rfl,compiled,lex,⟨create,vars⟩,flags⟩ :=
    Hoistable.assembled ok (Hoistable.from_origin origin off (by decide)) bound
      visit.inherited visit.found children false
  exact ⟨[id],bound,part,compiled,lex,by rw [vars];rfl,flags⟩


theorem unwrap (edge : Edge c .Statement ρ .LabelledStatement σ) (path : List Nat) :
    Focus c .Statement (.production .Statement ts ρ [.production .LabelledStatement us σ xs])
      path false ⟨.production .LabelledStatement us σ xs,0::path,false⟩ :=
  .next (by decide) edge (.leaf (by decide))

theorem compile_chain {kind : LabelAudit.Kind} {tree idNode body : Node} {path : List Nat}
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : Ready r opts n y s k) (route : Route s.tree s.path tree path)
    (visit : Visit n path tree) (known : Known tree)
    (layout : LabelAudit.Layout kind tree idNode body) (named : Named (base r) kind body) :
    Complete r opts n tree path := by
  obtain ⟨⟨name,_,decoded⟩,allowed,child⟩ := atLabel ok visit layout
  have childKnown := child_scope layout known
  have needs := ready tree path route kind idNode body layout named child allowed
  cases kind
  · cases target named with
    | final stop =>
      obtain ⟨sc,names,eq,vars⟩ := known_names childKnown
      exact complete layout decoded allowed ⟨sc,eq,vars⟩ (needs stop sc names eq vars)
    | @more ts us ρ σ xs edge origin =>
      have focus := unwrap (ts := ts) (us := us) (xs := xs) edge (0::2::path)
      have next : Visit n (0::0::2::path) (.production .LabelledStatement us σ xs) :=
        ⟨focus.found child.found,focus.inherit_mode child.inherited⟩
      obtain ⟨_,_,_,inner,keep⟩ := generated origin
      obtain ⟨sc,names,eq,_,vars,part,translated,flags⟩ :=
        compile_chain ok ready (.next route layout rfl) next childKnown inner keep
      exact complete layout decoded allowed (ns := names) ⟨sc,eq,vars⟩
        ⟨part,(focus.compile_eq r opts _).trans translated,flags⟩
  · obtain ⟨names,h,compiled⟩ := compile_function ok named childKnown child needs
    exact complete layout decoded allowed h compiled
termination_by sizeOf tree
decreasing_by exact smaller layout

end Ecma262.Runtime.StatementAudit.Labelled
