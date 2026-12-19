import Ecma262.Runtime.Tail.Resources.LexicalHistory
import Ecma262.Runtime.ArrowAudit.Closure
import Checks.CallAudit
import Checks.Arrow

namespace Checks.TailLexical
open Ecma262 Grammar Runtime Runtime.Tail.Resources.Lexical
open Checks.Arrow (lp rp arrow params supplemental)
open Checks.CallAudit (emptyArgs thisMember rhsExpr)
open Checks.PatternAudit (thisT thisRhs)
open Checks.ClassSyntax (MatchNT)
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def invokeThis : MatchNT .LeftHandSideExpression [thisT,lp,rp] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT,lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  iterate 2 prefixRule [thisT,lp,rp] leaving rest
  exact thisMember (rest := lp :: rp :: rest) (emptyArgs (rest := rest) .done)

def tokens (call : Bool) := thisT :: (if call then [lp,rp] else [])
def src (call : Bool) := lp :: rp :: arrow :: tokens call

def parsed (call : Bool) : Parse {} .ArrowFunction [.on .In] (src call) := by
  cases call
  · refine Derivation.call (part := src false) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := params) (ts := arrow :: tokens false)
      (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
    · refine Derivation.call (part := params) (ts := arrow :: tokens false) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
      exact .word (t := lp) rfl (.word (t := rp) rfl .done)
    · refine Derivation.call (part := tokens false) (ts := []) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) (.look rfl ?_) rfl .done
      refine Derivation.call (part := tokens false) (ts := []) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
      exact thisRhs (rest := []) .done
  · refine Derivation.call (part := src true) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := params) (ts := arrow :: tokens true)
      (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
    · refine Derivation.call (part := params) (ts := arrow :: tokens true) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
      exact .word (t := lp) rfl (.word (t := rp) rfl .done)
    · refine Derivation.call (part := tokens true) (ts := []) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) (.look rfl ?_) rfl .done
      refine Derivation.call (part := tokens true) (ts := []) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
      exact rhsExpr invokeThis (rest := []) .done

def tree (call : Bool) : Node :=
  match root (parsed call) with
  | .production nt ts env [.production a ps ρ _,tok,body] =>
    .production nt ts env [.production a ps ρ [root (supplemental ρ)],tok,body]
  | t => t

theorem valid (call : Bool) : Refines {} (root (parsed call)) (tree call) := by
  cases call
  all_goals
    refine .production (.cons ?_ (.cons .unchanged (.cons .unchanged .nil)))
    exact .arrow _ rfl (supplemental _) .unchanged

def program (call : Bool) : OrdinaryFunctionSyntax :=
  ⟨sourceText (src call), (tree call).children[0]?.getD (tree call),
   (tree call).children[2]?.getD (tree call),true,false,[],{}⟩

theorem translated (r : Realm) (call : Bool) :
    ScriptSyntax.translateBody r {strict := true} {} (tree call) =
      .ok (.expr (ScriptSyntax.arrowExpression (program call))) := by
  cases call <;> rfl

def certified (h : Heap) (ctx : ExecutionContext) (env : EnvId) (call : Bool) :
    Runtime.Tail.Resources.Lexical.Arrow {} where
  home := ctx.realm
  slots := ArrowAudit.closure h ctx env (program call)
  tail := call
  shape := by cases call <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  compiled := by cases call <;> rfl

open EnvironmentRecords (store)
variable {r : Realm} {factory next : ObjectId} {h : Heap} {k : Nat}

/-- Build the closures by evaluating each compiled expression in a
fresh enclosing function environment. The harness supplies the outer
activation and uses the real BindThisValue operation to link it. -/
def site (r : Realm) (factory : ObjectId) (id : EnvId) : ExecutionContext :=
  {realm := r, function := some factory, lexical := some id, variableEnv := some id}

def make (r : Realm) (factory : ObjectId) (call : Bool) (previous : Operand) : Evaluation := do
  let .value recv := previous | required none
  let id ← newEnv (.function (.create factory false r.globalEnv none))
  bindThisValue id recv
  withContext (site r factory id) ((ScriptSyntax.arrowExpression (program call)).eval r)

def build (r : Realm) (factory seed : ObjectId) : Nat → Evaluation
  | 0 => make r factory false (.value (.object seed))
  | n+1 => Program.bind (build r factory seed n) (make r factory true)

def extend (table : Table {}) (k : Nat)
    (a : Runtime.Tail.Resources.Lexical.Arrow {}) : Table {} :=
  fun fn => if fn = ⟨k⟩ then some a else table fn

theorem preserve {table : Table {}} {fn value : ObjectId}
    (p : Path table h fn n value) (free : h.objects ⟨k⟩ = none)
    (a : Runtime.Tail.Resources.Lexical.Arrow {}) :
    Path (extend table k a) h fn n value := by
  have keep {x y : ObjectId} {b} (bound : Bound table h x b y) :
      Bound (extend table k a) h x b y := by
    obtain ⟨_,live,_⟩ := bound.live
    have diff : x ≠ ⟨k⟩ := by intro eq;rw [eq,free] at live;contradiction
    exact ⟨by simp [extend,diff,bound.selected],bound.live,bound.outer⟩
  induction p with
  | last b no => exact .last (keep b) no
  | call b yes _ ih => exact .call (keep b) yes ih

theorem make_run (r : Realm) (factory next : ObjectId) (call : Bool)
    (room : Room h k) (table : Table {}) :
    ∃ f a, Runs (ecmaDispatch r) h (make r factory call (.value (.object next))) f
        (.ok (.value (.object ⟨k⟩))) ∧
      Bound (extend table k a) f ⟨k⟩ a next ∧ a.tail = call ∧
      Extends h f ∧ Room f (k+1) := by
  let env := FunctionEnv.create factory false r.globalEnv none
  let bare := store h ⟨k⟩ (.function env)
  let outer := {env with thisBinding := .initialized (.object next)}
  let bound := store bare ⟨k⟩ (.function outer)
  let ctx := site r factory ⟨k⟩
  let here := atStack bound (ctx :: bound.contexts)
  let a := certified here ctx ⟨k⟩ call
  let done := ArrowAudit.installed here ctx ⟨k⟩ (program call) ⟨k⟩ JSString.empty
  let f := atStack done bound.contexts
  have alloc : Runs (ecmaDispatch r) h (newEnv (.function env)) bare (.ok ⟨k⟩) :=
    .step (.newEnv (room k (Nat.le_refl _)).1) .done
  have bind : Runs (ecmaDispatch r) bare (bindThisValue ⟨k⟩ (.object next)) bound (.ok ()) :=
    (EnvironmentRecords.bind_this_iff (f := env) EnvironmentRecords.at_store).mpr
      (.inl ⟨rfl,rfl,rfl⟩)
  have body : Runs (ecmaDispatch r) here ((ScriptSyntax.arrowExpression (program call)).eval r)
      done (.ok (.value (.object ⟨k⟩))) :=
    (ArrowAudit.evaluation _).mpr ⟨⟨k⟩,⟨ctx,⟨k⟩,JSString.empty,rfl,rfl,
      (room k (Nat.le_refl _)).2.1,rfl,rfl⟩,rfl⟩
  have obj (i : ObjectId) (diff : i ≠ ⟨k⟩) : f.objects i = h.objects i := by
    simp only [f,atStack,done,ArrowAudit.installed,FunctionDefinitionAudit.created,
      Heap.set,diff,ite_false,here,bound,bare,store]
  have scope (i : EnvId) (diff : i ≠ ⟨k⟩) : f.envs i = h.envs i := by
    change bound.envs i = _
    exact (EnvironmentRecords.elsewhere diff).trans (EnvironmentRecords.elsewhere diff)
  refine ⟨f,a,?_,?_,rfl,?_,?_⟩
  · exact alloc.bind_normal (bind.bind_normal (GlobalAudit.restored.mpr ⟨_,body,rfl⟩))
  · exact ⟨by simp [extend],⟨_,Heap.get_set ..,rfl,rfl,rfl⟩,outer,
      EnvironmentRecords.at_store,rfl⟩
  · obtain ⟨envFree,objFree,_⟩ := room k (Nat.le_refl _)
    constructor
    · intro i c eq
      apply Eq.trans _ eq
      exact obj i (by intro same;rw [same,objFree] at eq;contradiction)
    · intro i e eq
      apply Eq.trans _ eq
      exact scope i (by intro same;rw [same,envFree] at eq;contradiction)
  · intro i hi
    obtain ⟨envFree,objFree,genFree⟩ := room i (by omega)
    exact ⟨(scope ⟨i⟩ (by simp;omega)).trans envFree,
      (obj ⟨i⟩ (by simp;omega)).trans objFree,genFree⟩

theorem build_run (r : Realm) (factory seed : ObjectId) (n : Nat) (room : Room h k) :
    ∃ f, ∃ table : Table {}, Runs (ecmaDispatch r) h (build r factory seed n) f
        (.ok (.value (.object ⟨k+n⟩))) ∧
      Path table f ⟨k+n⟩ n seed ∧ Room f (k+n+1) := by
  induction n with
  | zero =>
    obtain ⟨f,a,work,b,stop,_,fresh⟩ := make_run r factory seed false room (fun _ => none)
    exact ⟨_,_,work,.last b stop,fresh⟩
  | succ n ih =>
    obtain ⟨prior,table,work,p,fresh⟩ := ih
    obtain ⟨f,a,more,b,next,grows,now⟩ := make_run r factory ⟨k+n⟩ true fresh table
    exact ⟨_,_,work.bind_normal more,.call b next
      ((preserve p (fresh _ (Nat.le_refl _)).2.1 a).grows grows),now⟩

/-- For each n, successfully create the n+1 source closures and run
them by both real dispatch and the compact loop. The witness uses
the same final heap, result and original suspended caller stack. -/
theorem any_length (r : Realm) (factory seed : ObjectId) (n : Nat) (room : Room h k) :
    ∃ f, ∃ table : Table {}, ∃ final, Runs (ecmaDispatch r) h (build r factory seed n) f
        (.ok (.value (.object ⟨k+n⟩))) ∧
      Path table f ⟨k+n⟩ n seed ∧
      Runs (ecmaDispatch r) f (target ⟨k+n⟩) final (.ok (.object seed)) ∧
      Runs (ecmaDispatch r) f (execute table ⟨k+n⟩) final (.ok (.object seed)) ∧
      final.contexts = f.contexts := by
  obtain ⟨f,table,built,path,free⟩ := build_run r factory seed n room
  obtain ⟨last,direct,loop,restore⟩ := path.realized (initial := r)
    (host := {}) (policy := none) free
  exact ⟨_,_,_,built,path,direct,loop,restore⟩

/-- Even at unbounded depth every function environment and argument iterator
identity is distinct from earlier allocations of its kind. -/
theorem allocations (r : Realm) (factory seed : ObjectId) (n : Nat) (room : Room h k) :
    ∃ f, ∃ table : Table {}, ∃ final m ids its,
      Runs (ecmaDispatch r) h (build r factory seed n) f (.ok (.value (.object ⟨k+n⟩))) ∧
      Runs (ecmaDispatch r) f (target ⟨k+n⟩) final (.ok (.object seed)) ∧
      Walk (ecmaDispatch r) table f ⟨k+n⟩ ids its m seed ∧
      ids.length = n+1 ∧ its.length = n+1 ∧ ids.Nodup ∧ its.Nodup ∧
      final = atStack m f.contexts := by
  obtain ⟨f,table,final,built,path,direct,_⟩ := any_length r factory seed n room
  obtain ⟨_,m,ids,its,left,right,w,same⟩ := path.history.mp direct
  exact ⟨_,_,_,_,_,_,built,direct,w,left,right,w.fresh.1,w.fresh.2.1,same⟩

end Checks.TailLexical
