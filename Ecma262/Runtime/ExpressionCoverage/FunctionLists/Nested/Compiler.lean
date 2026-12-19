module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Chain

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
open Grammar SourceCode AnnexC StrictMode ScriptSyntax LoopAudit
open StatementAudit
open LegacyAudit (Pass)
open Flow (Aligned AtMode outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {ctx : Context} {x y n root : Node} {f : ParameterAudit.Frame} {path : List Nat}
  {entry : Entry} {src : Source} {d : Hoistable.Form}
open Hoistable (Form)
open FunctionBody.Declaration (bodyKind member)

variable {ts us vs ws : Stream} {ρ σ τ υ : Env} {k : NT} {xs : List Node}

def wrapper (ts : Stream) (ρ : Env) (us : Stream) (σ : Env) (vs : Stream) (τ : Env)
    (leaf : Node) := Hoistable.item ts ρ (Hoistable.decl us σ (Hoistable.hoist vs τ leaf))

theorem contains (x : Node) : Within (wrapper ts ρ us σ vs τ x) x := ⟨[0,0,0],rfl⟩

theorem unwrap (v : Valid ctx (wrapper ts ρ us σ vs τ (.production k ws υ xs))) :
    Valid ctx (.production k ws υ xs) := by
  have a := v.child (.head _) (fun _ => by cases ctx.cfg.strict <;> rfl)
  have b := a.child (.head _) (fun _ => by cases ctx.cfg.strict <;> rfl)
  exact b.child (.head _) (fun _ => by cases ctx.cfg.strict <;> rfl)

theorem unpack (yes : declaration x = true) (all : x.children.all walk = true) :
    ∃ ts ρ us σ vs τ k ws υ xs,
      x = wrapper ts ρ us σ vs τ (.production k ws υ xs) ∧
      header (.production k ws υ xs) = true ∧ walk (.production k ws υ xs) = true ∧
      k ∈ Hoistable.kinds := by
  unfold declaration at yes
  split at yes
  · rename_i ts ρ us σ vs τ leaf
    have kids := List.all_eq_true.mp all _ (.head _)
    have h := sub (sub kids (by decide) (.head _)) (by decide) (.head _)
    cases leaf with
    | production k ws υ xs =>
      refine ⟨_,_,_,_,_,_,_,_,_,_,rfl,yes,h,?_⟩
      simp only [header,Bool.and_eq_true,List.contains_iff_mem] at yes
      exact yes.1.1.1
    | _ => contradiction
  · contradiction

theorem assembled (m : k ∈ Hoistable.kinds) (name : JSString)
    (tag : leaf = Node.production k ws υ xs)
    (bound : boundNames leaf = .ok [name]) (p : ScriptBody)
    (fields : p.lexical = [] ∧ (∃ create, p.variables = [.function name create]) ∧
      p.freeBreak = false ∧ p.freeContinue = false ∧ p.usingDecl = false)
    (scope : p.blockScope = none)
    (done : ∀ tail, compile ctx.realm ctx.opts leaf (0::0::0::path) ctx.cfg tail = .ok (.body p)) :
    ∃ p, FunctionLists.Blocks.Element ctx (wrapper ts ρ us σ vs τ leaf) path tail p ∧ p.usingDecl = false := by
  obtain ⟨lex,⟨_,vars⟩,brk,cont,noResource⟩ := fields
  refine ⟨p,⟨?_,?_,?_,fun _ => brk,fun _ => cont⟩,noResource⟩
  · unfold wrapper Hoistable.item Hoistable.decl Hoistable.hoist
    rw [compile_wrapper (by decide),compile_wrapper (by decide),compile_wrapper (by decide)]
    exact done _
  · subst leaf
    exact normalFunction ⟨_,_,_,_,_,_,rfl⟩ m bound p lex ⟨_,vars⟩ scope
  · subst leaf
    exact Hoistable.matched ⟨_,_,_,_,_,_,rfl⟩ m bound p lex (by rw [vars]; rfl)

theorem lexical (p : Site ctx x) : StaticSeries.Checked x := by
  obtain ⟨_,_,_,_,ok,found,_,_⟩ := p
  exact StaticSeries.lexical_checked ok ⟨_,found⟩

theorem inBlock (s : Directive.Supply ctx x) (p : Site ctx x) (v : Valid ctx x)
    (choice : special x = true) (all : x.children.all walk = true) (ih : Induction x) :
    InBlock ctx x := by
  rcases Bool.or_eq_true_iff.mp choice with choice|labelled
  case inr => exact labelItem s p v labelled all ih
  rcases Bool.or_eq_true_iff.mp choice with decl|cls
  case inr => exact classItem s p v cls all ih
  obtain ⟨ts,ρ,us,σ,vs,τ,k,ws,υ,xs,rfl,head,below,m⟩ := unpack decl all
  have pos := contains (ts := ts) (ρ := ρ) (us := us) (σ := σ) (vs := vs) (τ := τ)
    (.production k ws υ xs)
  have small := unwrap v
  obtain ⟨d,eq,good⟩ := form (s.grammar pos) head
  rw [eq] at head below small
  have pos : Within (wrapper ts ρ us σ vs τ (.production k ws υ xs)) d.node := by rw [← eq]; exact pos
  have atLeaf := p.down pos
  have leafSupply := supply_down s pos
  obtain ⟨names,shape⟩ := header_form d head below
  obtain ⟨id,checked⟩ := static atLeaf names
  have inside : Directive.Supply (inner ctx d) d.body → Valid (inner ctx d) d.body →
      Supplied (inner ctx d) accepts d.body := by
    intro supply _ y loc valid test
    have smaller := Nat.lt_of_le_of_lt loc.le (pos.child (member d)).smaller
    exact ih y smaller (supply_down supply loc) ((inner_body atLeaf).down loc) valid test
  refine ⟨⟨_,_,_,rfl⟩,?_⟩
  intro path tail
  obtain ⟨program,data⟩ := inputs (path := 0::0::0::path) leafSupply small atLeaf good checked inside shape
  rw [eq]
  exact assembled m id eq.symm checked.bound _ (d.output_fields _ (0::0::0::path) id)
    (by unfold Hoistable.Form.output; cases d.generator <;> rfl)
    (Hoistable.compile good checked data)

theorem deeper (s : Directive.Supply ctx x) (p : Site ctx x) (v : Valid ctx x)
    (yes : statement x = true) (all : x.children.all checked = true) (ih : Induction x) :
    Compiled ctx x := by
  unfold statement at yes
  split at yes
  · rename_i ts ρ us σ xs
    let stmt := Node.production .Statement us σ xs
    have below : Below (.production .StatementListItem ts ρ [stmt]) stmt :=
      (Within.self _).child (.head _)
    have good : checked stmt = true := List.all_eq_true.mp all _ (.head _)
    have supply := supply_down s below.position
    have sub := p.down below.position
    have added : Flow.Offered ctx stmt eligible := by
      intro y loc valid tag extra
      have smaller := Nat.lt_of_le_of_lt loc.le below.smaller
      have recurse : Induction y := fun z small => ih z (Nat.lt_trans small smaller)
      exact (inBlock (supply_down supply loc) (sub.down loc) valid (inList tag extra)
        (at_decl loc good extra) recurse).2
    refine ⟨⟨_,_,_,rfl⟩,?_⟩
    intro path tail
    have functions : Flow.Web.Functions ctx stmt eligible := functionArm supply sub good (fun z small => ih z (Nat.lt_trans small below.smaller))
    have forIn : Flow.ForInOf.Annex.Extra ctx stmt eligible := initializedBody supply sub good (fun z small => ih z (Nat.lt_trans small below.smaller))
    have run := Flow.compileUsing added functions forIn supply.toSupply (lexical sub)
      (fun _ => sub.cert.toPermits) (.self _) (Jumps.child_valid v (by decide) (.head _))
      yes (0::path) tail
    obtain ⟨_,elem⟩ := Flow.toElement (ts := ts) (ρ := ρ) run
    exact elem.item
  · contradiction

theorem item (s : Directive.Supply ctx x) (p : Site ctx x) (v : Valid ctx x)
    (yes : accepts x = true) : Compiled ctx x := by
  induction x using WellFounded.induction (measure (fun node : Node => sizeOf node)).wf generalizing ctx
  rename_i x ih
  rcases Bool.or_eq_true_iff.mp yes with old|added
  · exact Flow.supplied s.toSupply (lexical p) p.cert.toPermits x (.self _) v old
  rcases Bool.or_eq_true_iff.mp added with decl|stmt
  · obtain ⟨choice,all⟩ := Bool.and_eq_true_iff.mp decl
    obtain ⟨tag,run⟩ := inBlock s p v choice all ih
    refine ⟨tag,?_⟩
    intro path tail
    obtain ⟨_,elem,_⟩ := run path tail
    exact elem.item
  · obtain ⟨test,all⟩ := Bool.and_eq_true_iff.mp stmt
    exact deeper s p v test all ih

theorem supplied (s : Directive.Supply ctx root) (p : Site ctx root) : Supplied ctx accepts root :=
  fun _ pos => item (supply_down s pos) (p.down pos)

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
