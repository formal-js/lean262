module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.BlockScope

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
open ExpressionCoverage.Classes (strict)
open DeclarationAudit (children_cons children_nil terminal)

def Compiled (ctx : Context) (x : Node) : Prop :=
  (∃ ts ρ xs, x = .production .StatementListItem ts ρ xs) ∧ ∀ path tail, Item ctx x path tail

def Induction (x : Node) := ∀ y, sizeOf y < sizeOf x → ∀ {ctx : Context},
  Directive.Supply ctx y → Site ctx y → Valid ctx y → accepts y = true → Compiled ctx y

theorem classItem (s : Directive.Supply ctx x) (p : Site ctx x) (v : Valid ctx x)
    (yes : localClass x = true) (all : x.children.all walk = true) (ih : Induction x) :
    InBlock ctx x := by
  unfold localClass at yes
  split at yes
  · rename_i ts ρ us σ vs τ kw nt η ns bs β ys
    let name := Node.production .BindingIdentifier nt η ns
    let tail := Node.production .ClassTail bs β ys
    let root := Node.production .ClassDeclaration vs τ [.terminal kw,name,tail]
    let outer := Node.production .Declaration us σ [root]
    let top := Node.production .StatementListItem ts ρ [outer]
    have loc : Below top root := ((Within.self top).child (.head _)).position.child (.head _)
    have body : walk root = true :=
      sub (List.all_eq_true.mp all outer (.head _)) (by decide) (.head _)
    have on := Directive.of_class loc.position (.inr rfl)
    have source := p.enter on
    have supply := Directive.Supply.inherited (Directive.innerSupply s on)
    have input : Input (strict ctx) .ClassDeclaration root := Directive.input s v on rfl
    have list : Supplied (strict ctx) accepts root := by
      intro y whereIs valid test
      exact ih y (Nat.lt_of_le_of_lt whereIs.le loc.smaller) (supply_down supply whereIs)
        (source.down whereIs) valid test
    have members := classChildren rfl body source supply list
    have checked : ExpressionCoverage.Classes.Checked ctx root := by
      obtain ⟨_,_,_,_,ok,found,_,_⟩ := source
      exact ExpressionCoverage.Classes.checked_at_site ok ⟨_,found⟩
    have tails : ExpressionCoverage.Classes.Tails ctx root := ExpressionCoverage.Classes.Ready.tails ⟨members,checked⟩
    have tm : tail ∈ root.children := .tail _ (.tail _ (.head _))
    have gen := supply.grammar (child tm).position
    have slot : ExpressionCoverage.Classes.Site ctx root tail :=
      ⟨ExpressionCoverage.Classes.called gen,input.valid.child tm (fun _ => rfl),
        child tm,_,tm,rfl,[],.self⟩
    have pass : Pass (boundNames name) := by
      change (boundNames name).isOk = true at yes
      cases eq : boundNames name <;> rw [eq] at yes
      · contradiction
      · exact ⟨_,rfl⟩
    have nameSite : Site (strict ctx) name := source.down ⟨[1],rfl⟩
    obtain ⟨id,bound,decode,ok⟩ := Site.identifier (f := ⟨nt,η,ns⟩) nameSite pass
    refine ⟨⟨_,_,_,rfl⟩,?_⟩
    intro path flag
    let addr := 0::0::path
    have binding := DeclarationAudit.compile_id (r := ctx.realm) (opts := ctx.opts)
      (cfg := (strict ctx).cfg) (path := 1::addr) ok ok decode
    obtain ⟨base,es,proof,_⟩ := tails _ _ _ tm slot (2::addr)
    let program := ClassAudit.body ctx.cfg root base es (some id)
    refine ⟨program,⟨?_,normalClass (ts := vs) (ρ := τ) (xs := [.terminal kw,name,tail]) (id := id) ⟨ts,ρ,us,σ,rfl⟩ bound program rfl rfl rfl,StatementAudit.Classes.matched (ts := vs) (ρ := τ) (xs := [.terminal kw,name,tail]) (id := id) ⟨ts,ρ,us,σ,rfl⟩ bound program rfl rfl,fun _ => rfl,fun _ => rfl⟩,rfl⟩
    rw [compile_wrapper (by decide),compile_wrapper (by decide)]
    change compile ctx.realm ctx.opts root addr ctx.cfg false = _
    unfold root
    rw [StatementAudit.Classes.assemble (r := ctx.realm) (opts := ctx.opts)
      (nt := .ClassDeclaration) (cfg := ctx.cfg) (by decide) trivial
      (children_cons terminal (children_cons binding (children_cons proof children_nil)))]
    rfl
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
