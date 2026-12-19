module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exports

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Blocks (Normal lex vars result legacy)
open StatementAudit.Conditional (one two)
open Iteration (after)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y : Node} {ts us vs ws a b kw lp rp sep it br dk semi : Grammar.Stream}
  {ρ σ τ υ α β φ κ : Env} {xs ys zs ls rs : List Node} {path : List Nat} {tail allow inner : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT} {test : Syntax.Expr}


def Branch (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool) :=
  ∃ p, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p) ∧ Exports allow x p

def Offered (ctx : Context) (root : Node) (offer : Node → Bool) :=
  ∀ y, Within root y → Valid ctx y → y.symbol = some .StatementListItem → offer y = true →
    ∀ path tail, ∃ p, Blocks.Element ctx y path tail p ∧ p.usingDecl = false

theorem old (s : ParameterOperands.Supply ctx root) (loc : Within root x)
    (v : Valid ctx x) (yes : Jumps.arm allow x = true) (path : List Nat) (tail : Bool) :
    Branch ctx allow x path tail := by
  have form := Jumps.arm_of_test yes
  obtain ⟨p,h,good⟩ := form.compiled s loc v path tail
  refine ⟨p,h,⟨[],form.empty,?_⟩,good.lex,by rw [good.noScope]; rfl,good.noResource,?_,
    fun off => ⟨good.noBreak off,good.noContinue off⟩⟩
  · rw [good.vars]; rfl
  · unfold blockVars; rw [good.vars]; rfl

theorem var (s : ParameterOperands.Supply ctx root)
    (loc : Within root (.production .Statement ts ρ [.production .VariableStatement us σ xs]))
    (v : Valid ctx (.production .Statement ts ρ [.production .VariableStatement us σ xs]))
    (path : List Nat) (tail : Bool) :
    Branch ctx allow (.production .Statement ts ρ [.production .VariableStatement us σ xs]) path tail := by
  have site : StaticSeries.Site ctx root (.production .VariableStatement us σ xs) :=
    ⟨s,(loc.child (.head _)).position,Jumps.child_valid v (by decide) (.head _)⟩
  obtain ⟨first,t,e,cs,semi,rfl,word,_⟩ := StatementAudit.Bindings.var_shape site.input.generated
  obtain ⟨items,done,scope⟩ := StaticSeries.entries (v := true)
    (site.child (by decide) (.tail _ (.head _))) (1::0::path)
  obtain ⟨ds,eq,names⟩ := scope rfl
  refine ⟨ScriptSyntax.variables ctx.cfg.strict items,?_,⟨ds,?_,?_⟩,rfl,rfl,rfl,?_,fun _ => ⟨rfl,rfl⟩⟩
  · apply Jumps.wrap
    have result := (DeclarationAudit.compile_var (span := us) (ρ := σ) (semi := semi) word done).2
    cases tail <;> exact result
  · change only (scopes (.production (DeclarationAudit.listNT true) t e cs)) = _
    rw [eq]; rfl
  · rw [names]
    clear names eq scope done
    induction items with
    | nil => rfl
    | cons a items ih => simpa [ScriptSyntax.variables,DeclarationAudit.names,IR.VarDecl.names] using congrArg (List.append a.1) (Except.ok.inj ih)
  · simp [blockVars,ScriptSyntax.variables,List.filter_map,Function.comp_def]
    rw [List.filter_eq_self.mpr (by simp)]

theorem toElement (h : Branch ctx allow (.production .Statement us σ xs) (0::path) tail) :
    ∃ p, Blocks.Element ctx (.production .StatementListItem ts ρ [.production .Statement us σ xs])
      path tail p allow := by
  obtain ⟨p,run,h⟩ := h
  obtain ⟨ds,eq,names⟩ := h.source
  have noFns : blockFunctions p = [] := by
    unfold blockFunctions
    rw [← h.vars]
    unfold blockVars
    simp [List.filterMap_eq_nil_iff]
    intro d _ test
    cases d <;> first | contradiction | rfl
  refine ⟨p,?_,⟨_,eq,?_,?_⟩,⟨_,eq,?_,?_⟩,fun off => (h.clear off).1,fun off => (h.clear off).2⟩
  · cases tail <;> exact pass .item run
  · have sc := h.localScope
    cases e : p.blockScope <;> simp [e] at sc <;> simp [lex,blockNames,ScriptBody.list,blockDecls,e,h.lex,noFns,sc]
    all_goals rfl
  · change namesOf ds = _
    rw [names]
    have a := h.vars
    unfold blockVars at a
    simp [vars,ScriptBody.list,blockVars,a]
  · simp [StatementAudit.lexical,h.lex]; rfl
  · simp only [StatementAudit.variables,List.flatMap_cons,List.flatMap_nil,List.append_nil]; exact names

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
