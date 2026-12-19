module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Declaration

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
open Grammar SourceCode ScriptSyntax LoopAudit Declarations
open StatementAudit.ForLoops (Checked Items position project)
open ForOfAudit (Mode Lhs)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {root x y : Node} {ts us vs br it : Grammar.Stream}
  {ρ σ τ φ κ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {c cfg : Config} {p : Piece} {ps : List Piece} {ss : List Slot}
  {k j nt : NT}

variable {i : Nat}

open StatementAudit.ForLoops (bodyVars)

/-- The var list exported from a loop has no hoistable entries, including
when a labelled function is the body of a legacy for-in. -/
def Clean (p : Piece) (legacy : Bool := false) : Prop :=
  ∀ b, p = .body b →
    blockVars {b with variables := bodyVars legacy b} = bodyVars legacy b

def Each (ctx : Context) (all xs : List Node) (path : List Nat) (tail : Bool) (i : Nat) (legacy : Bool := false) : Prop :=
  ∀ j nt us σ ys, xs[j]? = some (.production nt us σ ys) →
    ∃ p, compile ctx.realm ctx.opts (.production nt us σ ys) ((i+j)::path) ctx.cfg
          (Tail.child .ForInOfStatement all (i+j) && tail) = .ok p ∧
      StatementAudit.ForLoops.Item ctx.realm ctx.opts ctx.cfg legacy (ForOfAudit.role (.call nt)) (.production nt us σ ys) p ∧
      Clean p legacy

private def fromIndex (ctx : Context) (all xs : List Node) (path : List Nat) (tail : Bool) (i : Nat) :=
  ((Node.foldChildren (compileNode ctx.realm ctx.opts) xs).zipIdx i).mapM fun (f,j) =>
    f (j::path) ctx.cfg (Tail.child .ForInOfStatement all j && tail)

private theorem translate {legacy : Bool} (all : List Node) (slice : all.drop i = xs)
    (layout : xs.map position = ss.map some) (each : Each ctx all xs path tail i legacy) :
    ∃ ps, fromIndex ctx all xs path tail i = .ok ps ∧
      Items ctx.realm ctx.opts ctx.cfg legacy ss xs ps ∧ ∀ p ∈ ps, Clean p legacy := by
  induction xs generalizing ss i with
  | nil =>
    cases ss <;> first | contradiction | exact ⟨[],rfl,.nil,by simp⟩
  | cons node xs ih =>
    cases ss with
    | nil => contradiction
    | cons front ss =>
      obtain ⟨head,more⟩ := List.cons.inj layout
      have later : Each ctx all xs path tail (i+1) legacy := by
        intro j nt a b rest m
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using each (j+1) nt a b rest m
      have drop : all.drop (i+1) = xs := by rw [← List.drop_drop,slice];rfl
      obtain ⟨ps,done,items,clean⟩ := ih drop more later
      have row : ∃ p, compile ctx.realm ctx.opts node (i::path) ctx.cfg
          (Tail.child .ForInOfStatement all i && tail) = .ok p ∧
          StatementAudit.ForLoops.Item ctx.realm ctx.opts ctx.cfg legacy front node p ∧ Clean p legacy := by
        cases node with
        | token => contradiction
        | terminal t =>
          cases Option.some.inj head
          exact ⟨_,rfl,.word rfl,fun _ h => by contradiction⟩
        | production nt t env cs =>
          cases Option.some.inj head
          exact each 0 nt t env cs rfl
      obtain ⟨p,code,g,good⟩ := row
      refine ⟨p::ps,?_,.cons g items,?_⟩
      · unfold fromIndex at done ⊢
        unfold compile at code
        simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,code,done]
        rfl
      · intro v mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact good
        · exact clean v m

theorem parts {legacy : Bool} (layout : xs.map position = ss.map some) (each : Each ctx xs xs path tail 0 legacy) :
    ∃ ps, pieces ctx.realm ctx.opts .ForInOfStatement xs path ctx.cfg tail = .ok ps ∧
      Items ctx.realm ctx.opts ctx.cfg legacy ss xs ps ∧ ∀ p ∈ ps, Clean p legacy := by
  obtain ⟨ps,done,items,clean⟩ := translate (i := 0) (xs := xs) xs rfl layout each
  refine ⟨ps,?_,items,clean⟩
  simp only [pieces,show (NT.ForInOfStatement == NT.IfStatement) = false from rfl,
    Bool.false_eq_true,ite_false,bind_pure]
  exact done


def Children (ctx : Context) (root : Node) (xs : List Node) :=
  ∀ a α ys, Node.production .Statement a α ys ∈ xs → ∀ path tail,
    Within root (.production .Statement a α ys) →
    Valid ctx (.production .Statement a α ys) → Branch ctx true (.production .Statement a α ys) path tail

theorem each (s : ParameterOperands.Supply ctx root)
    (pos : Within root (.production .ForInOfStatement us σ xs))
    (v : Valid ctx (.production .ForInOfStatement us σ xs))
    (pass : header us σ xs = true)
    (children : Children ctx root xs)
    (path : List Nat) (tail : Bool) :
    Each ctx xs xs path tail 0 := by
  intro i nt t e ns h
  rw [Nat.zero_add]
  have mem := List.mem_of_getElem? h
  have here := pos.child mem
  have seen := child_valid v (by decide) mem
  have input : Input ctx nt (.production nt t e ns) := ⟨s.grammar here.position,seen⟩
  have m := permitted pass mem
  by_cases stmt : nt = .Statement
  · subst nt
    obtain ⟨b,done,info⟩ := children _ _ _ mem (i::path) (Tail.child .ForInOfStatement xs i && tail)
      here.position seen
    refine ⟨.body b,done,.body ?_,?_⟩
    · obtain ⟨ds,sc,names⟩ := info.source
      unfold varDeclaredNames
      rw [sc];exact names
    · rintro _ eq
      cases eq;exact info.vars
  have no : Tail.child .ForInOfStatement xs i = false := by
    simp [Tail.child,h,Node.symbol,stmt]
  rw [no,Bool.false_and]
  have solved : SolvedChild ctx (i::path) nt (.production nt t e ns) := by
    simp only [allowed,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain ⟨_,done,_⟩ := (s.smaller _ here).typed (by decide) (by decide) input (i::path) false
      exact ⟨_,done,.expr⟩
    · obtain ⟨_,done,_⟩ := (s.smaller _ here).typed (by decide) (by decide) input (i::path) false
      exact ⟨_,done,.rhs⟩
    · obtain ⟨_,done,data⟩ := (s.smaller _ here).typed (by decide) (by decide) input (i::path) false
      exact ⟨_,done,.ref data.target⟩
    · obtain ⟨_,done⟩ := (s.smaller _ here).pattern input (i::path)
      exact ⟨_,done,.assign⟩
    · exact bindingItem s here.position seen (i::path)
    · exact declarationItem s here.position seen (i::path) (fun _ => legal pass mem)
    · contradiction
  obtain ⟨p,done,item⟩ := solved
  refine ⟨p,done,item,?_⟩
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
  all_goals cases item <;> intro _ e <;> contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
