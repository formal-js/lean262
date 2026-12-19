import Ecma262.Runtime.CallableAuditHistoryNested
import Checks.CallableAudit

namespace Checks.CallableAuditHistory
open Ecma262 Ecma262.Grammar Ecma262.Runtime Runtime.Invariants
open Runtime.InvariantAudit Runtime.InvariantAudit.Inherited
open Runtime.CallableAudit Runtime.CallableAudit.Nested
open Checks.Arrow (lp rp arrow params supplemental)
open Checks.CallAudit (dot c nullT)
open Checks.ClassSyntax (MatchNT className eqToken)
open Checks.CallableAudit (self memberC keyC)
open Checks.ArgumentAudit (nullRhs)
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rhs : MatchNT .AssignmentExpression [self,dot,c,eqToken,nullT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [self,dot,c,eqToken,nullT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl next
  refine Derivation.call (part := [self,dot,c]) (ts := eqToken :: nullT :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl (nullRhs (rest := rest) .done))
  prefixRule [self,dot,c] leaving (eqToken :: nullT :: rest)
  exact memberC (rest := eqToken :: nullT :: rest) .done

/-- Actual grammar for () => this.C=null. -/
def src := [lp,rp,arrow,self,dot,c,eqToken,nullT]
def actual : Parse {} .ArrowFunction [.on .In] src := by
  refine Derivation.call (part := src) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := params) (ts := [arrow,self,dot,c,eqToken,nullT])
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
  · refine Derivation.call (part := params) (ts := [arrow,self,dot,c,eqToken,nullT]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .word (t := lp) rfl (.word (t := rp) rfl .done)
  · refine Derivation.call (part := [self,dot,c,eqToken,nullT]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl ?_) rfl .done
    refine Derivation.call (part := [self,dot,c,eqToken,nullT]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact rhs (rest := []) .done

def tree : Node :=
  match root actual with
  | .production nt ts env [.production a ps ρ _,tok,body] =>
    .production nt ts env [.production a ps ρ [root (supplemental ρ)],tok,body]
  | t => t

theorem valid : Refines {} (root actual) tree := by
  refine .production (.cons ?_ (.cons .unchanged (.cons .unchanged .nil)))
  exact .arrow _ rfl (supplemental _) .unchanged

def slots (scope : EnvId) : FunctionSlots :=
  {sourceText := sourceText src,params := tree.children[0]?.getD tree,
   code := tree.children[2]?.getD tree,strict := true,thisMode := .lexical,
   scope,privateEnv := none,origin := none}


def body (r : Realm) : Evaluation :=
  asValue (assign r (member r className) false none (.expression (.done (.value .null))))

theorem compiles (r : Realm) (scope : EnvId) :
    compileFunction r (slots scope) {} = .ok (code (returnStatement r (some (body r)))) := by rfl

theorem concise (scope : EnvId) : Concise (slots scope) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩



/-- A small local store. The target is itself callable, with a null
prototype. Its non-configurable getter at A assigns C. The setter at
C deletes C and is therefore reached only on the first read of A. -/
def target : ObjectId := ⟨0⟩
def getterId : ObjectId := ⟨1⟩
def setterId : ObjectId := ⟨2⟩
def scope : EnvId := ⟨0⟩
def keyA := Key.str ⟨[65],by decide⟩
def atA : Property := ⟨.accessor (some getterId) none,true,false⟩
def atC : Property := ⟨.accessor none (some setterId),true,true⟩
def datum : Property := ⟨.data .null true,true,true⟩

def arrowCell (r : Realm) (s : FunctionSlots) : Cell :=
  {base := Ordinary.create none,callable := true,flavor := .function s,realm := some r}

def obj (r : Realm) : Cell :=
  {arrowCell r (slots scope) with base := ((Ordinary.create none).put keyA atA).put keyC atC}

def start (r : Realm) : Heap :=
  {objects := fun i =>
     if i = target then some (obj r) else if i = getterId then some (arrowCell r (slots scope))
     else if i = setterId then some (arrowCell r (Checks.CallableAudit.slots scope)) else none
   envs := fun i => if i = scope then some (.function Checks.CallableAudit.enclosing) else none}

theorem targetKind (r : Realm) : Callable.Kind {} (obj r) :=
  .function (s := slots scope) rfl rfl ⟨r,_,rfl,compiles r scope⟩

theorem targets (r : Realm) : Targets {} (· = target) (start r) := by
  rintro _ rfl
  refine ⟨obj r,rfl,targetKind _,?_⟩
  intro k p hit
  simp only [obj,Ordinary.put,Ordinary.create] at hit
  split at hit
  · cases hit
    exact ⟨callable_none _,(callable_some _ _).mpr
      ⟨arrowCell r (Checks.CallableAudit.slots scope),rfl,rfl⟩⟩
  split at hit
  · cases hit
    exact ⟨(callable_some _ _).mpr ⟨arrowCell r (slots scope),rfl,rfl⟩,callable_none _⟩
  contradiction

theorem chain (r : Realm) (need : Request → Prop) (allowed : ObjectId → Prop)
    (get : need (.read keyA) → allowed getterId) (put : need (.write keyC) → allowed setterId) :
    Chain {} (start r) need allowed target := by
  refine .stop (c := obj r) rfl (.inl (targetKind _)) ?_ rfl
  intro k
  simp only [obj,Ordinary.put,Ordinary.create]
  split
  · subst k;exact ⟨fun _ _ eq => by contradiction,fun _ yes eq => by cases eq;exact put yes⟩
  split
  · subst k;exact ⟨fun _ yes eq => by cases eq;exact get yes,fun _ _ eq => by contradiction⟩
  exact True.intro

theorem inner (r : Realm) : Plan {} (start r) setterId := by
  refine .arrow (u := arrowCell r (Checks.CallableAudit.slots scope)) (outer := Checks.CallableAudit.enclosing)
    (holder := target) (home := r) (need := fun _ => False) (allowed := fun _ => False)
    rfl rfl rfl rfl (Checks.CallableAudit.concise _) (Checks.CallableAudit.compiles r scope)
    rfl rfl (.erase className) (chain r _ _ (fun no => no) (fun no => no)) (fun _ no => no.elim)

theorem outer (r : Realm) : Plan {} (start r) getterId := by
  refine .arrow (u := arrowCell r (slots scope)) (outer := Checks.CallableAudit.enclosing)
    (holder := target) (home := r) (need := (· = .write keyC)) (allowed := (· = setterId))
    rfl rfl rfl rfl (concise _) (compiles r scope)
    rfl rfl (.put (key := className) rfl (.constant .null)) (chain r _ _ ?_ (fun _ => rfl)) ?_
  · intro bad;contradiction
  rintro _ rfl;exact inner r

theorem getA (r : Realm) (recv : Value) :
    Supported {} (· = target) (start r) target (.get keyA recv) :=
  .get (chain r (· = .read keyA) _ (fun _ => outer r) (fun no => by contradiction)) rfl recv


variable {r : Realm} {h f : Heap} {u : Cell} {id : EnvId} {it : ObjectId}

def begin (h : Heap) (r : Realm) (id : EnvId) (it : ObjectId) :=
  afterSetup h r getterId (slots scope) [] id it

theorem readA (recv : Value)
    (hit : h.objects target = some u) (kind : Callable.Kind {} u) (own : u.base.own keyA = some atA)
    (getter : h.objects getterId = some (arrowCell r (slots scope)))
    (env : h.envs scope = some (.function Checks.CallableAudit.enclosing))
    (fresh : h.envs id = none) (free : h.objects it = none) (unused : h.generators it = none)
    (store : Runs (ecmaDispatch r) (begin h r id it)
      (invoke target (.set keyC .null (.object target))) f (.ok true)) :
    realized r (ecmaDispatch r)
      ⟨h,{f with contexts := h.contexts},normal target (.get keyA recv) .null⟩ := by
  refine ⟨⟨rfl,⟨_,hit,rfl⟩,Runs.expose_normal _ ?_⟩,True.intro⟩
  have path : Path (ecmaDispatch r) h keyA target (some atA) := .hit (.of_kind hit kind) own
  apply (get_body (concise scope) getter rfl rfl rfl (compiles r scope) path).mpr
  refine ⟨id,it,f,fresh,free,unused,Runs.expose_normal _ ?_,rfl⟩
  have lhs : TemplateAudit.Exact (ecmaDispatch r) (begin h r id it)
      (member r className) (begin h r id it) (field target className) :=
    (Captured.setup (concise scope) fresh env rfl).member
  have put : Runs (ecmaDispatch r) (begin h r id it)
      (putValue r (field target className) .null) f (.ok ()) := by
    change Runs _ _ ((invoke target (.set keyC .null (.object target))).bind
      (fun yes => if !yes && true then .raise .typeError else .done ())) _ _
    exact store.bind_normal .done
  have assignNull : Runs (ecmaDispatch r) (begin h r id it)
      (assign r (member r className) false none (.expression (.done (.value .null)))) f (.ok .null) := by
    unfold assign
    apply lhs.run.bind_normal
    exact put.bind_normal .done
  have bodyNull : Runs (ecmaDispatch r) (begin h r id it) (body r) f (.ok (.value .null)) :=
    assignNull.bind_normal .done
  have val : Runs (ecmaDispatch r) (begin h r id it) (evalValue r (body r)) f (.ok .null) :=
    bodyNull.bind_normal .done
  have ret : Runs (ecmaDispatch r) (begin h r id it)
      (returnStatement r (some (body r))) f (.ok (.returnValue .null)) := val.bind_normal .done
  exact ret.bind_normal .done

def firstEntry (r : Realm) := begin (start r) r ⟨1⟩ ⟨3⟩
def innerEntry (r : Realm) :=
  afterSetup (firstEntry r) r setterId (Checks.CallableAudit.slots scope) [.null] ⟨2⟩ ⟨4⟩
def removed (r : Realm) := {obj r with base := (obj r).base.remove keyC}
def innerExit (r : Realm) :=
  {(innerEntry r).set target (removed r) with contexts := (firstEntry r).contexts}
def afterFirst (r : Realm) := {innerExit r with contexts := (start r).contexts}

theorem first (r : Realm) (recv : Value) :
    realized r (ecmaDispatch r)
      ⟨start r,afterFirst r,normal target (.get keyA recv) .null⟩ := by
  apply readA (u := obj r) (f := innerExit r) (id := ⟨1⟩) (it := ⟨3⟩)
    recv rfl (targetKind _) rfl rfl rfl rfl rfl rfl
  have route : Path (ecmaDispatch r) (firstEntry r) keyC target (some atC) :=
    .hit (.of_kind (c := obj r) rfl (targetKind _)) rfl
  apply (set_body (c := arrowCell r (Checks.CallableAudit.slots scope))
    (Checks.CallableAudit.concise scope) rfl rfl rfl rfl (Checks.CallableAudit.compiles r scope)
    route).mpr
  refine ⟨.ok (.boolean true),?_,rfl⟩
  apply (delete_iff (outer := Checks.CallableAudit.enclosing) (holder := target)
    (p := atC) (Checks.CallableAudit.concise scope) rfl rfl rfl (targetKind r) rfl).mpr
  exact ⟨⟨2⟩,⟨4⟩,_,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩


def secondEntry (r : Realm) := begin (afterFirst r) r ⟨3⟩ ⟨5⟩
def secondExit (r : Realm) :=
  Inherited.saved (secondEntry r) target (removed r)
    ((removed r).base.defineOwnProperty keyC (dataDescriptor .null))
def afterSecond (r : Realm) := {secondExit r with contexts := (afterFirst r).contexts}

theorem second (r : Realm) (recv : Value) :
    realized r (ecmaDispatch r)
      ⟨afterFirst r,afterSecond r,normal target (.get keyA recv) .null⟩ := by
  apply readA (u := removed r) (f := secondExit r) (id := ⟨3⟩) (it := ⟨5⟩)
    recv rfl ((targetKind _).update _) rfl rfl rfl rfl rfl rfl
  have here : OrdinaryAt (ecmaDispatch r) (secondEntry r) target (removed r) :=
    .of_kind rfl ((targetKind r).update _)
  have gone : (removed r).base.own keyC = none := rfl
  have last : (removed r).base.prototype = none := rfl
  change Runs (ecmaDispatch r) (secondEntry r)
    (invoke target (.set keyC .null (.object target))) (secondExit r) (.ok true)
  rw [StringInstances.invoke_iff here.live (p := ordinarySet _ _ _ _)
    (here.methods (.set keyC .null (.object target)) True.intro)]
  simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind (here.own keyC),gone,
    ordinarySetWithOwnDescriptor,Option.isNone_none,↓reduceIte,ProxyAudit.exact_bind here.parent,last]
  have descriptor := (here.define keyC (dataDescriptor .null)).run
  apply (here.own keyC).run.bind_normal
  exact descriptor

def events (r : Realm) (recv : Value) : List Invocation :=
  [⟨start r,afterFirst r,normal target (.get keyA recv) .null⟩,
   ⟨afterFirst r,afterFirst r,normal target (.own keyC) none⟩,
   ⟨afterFirst r,afterSecond r,normal target (.get keyA recv) .null⟩,
   ⟨afterSecond r,afterSecond r,normal target (.own keyC) (some datum)⟩]

private theorem ownNow (live : h.objects target = some u) (kind : Callable.Kind {} u)
    {p : Option Property} (own : u.base.own keyC = p) :
    realized r (ecmaDispatch r) ⟨h,h,normal target (.own keyC) p⟩ := by
  have here : OrdinaryAt (ecmaDispatch r) h target u := .of_kind live kind
  have ok := here.own keyC
  rw [own] at ok
  exact ⟨⟨rfl,⟨_,live,rfl⟩,Runs.expose_normal _ ok.run⟩,True.intro⟩

theorem repeated (r : Realm) (recv : Value) :
    Trace r (ecmaDispatch r) (fun _ => False) (start r) (events r recv) (afterSecond r) ∧
    Inherited.Result (ecmaDispatch r) initial (start r) (events r recv) (afterSecond r) ∧
    Plan {} (afterSecond r) getterId := by
  have absent : realized r (ecmaDispatch r)
      ⟨afterFirst r,afterFirst r,normal target (.own keyC) none⟩ :=
    ownNow (u := removed r) rfl ((targetKind _).update _) rfl
  have present : realized r (ecmaDispatch r)
      ⟨afterSecond r,afterSecond r,normal target (.own keyC) (some datum)⟩ :=
    ownNow (u := {obj r with base := (removed r).base.put keyC datum}) rfl ((targetKind _).update _) rfl
  have run : Trace r (ecmaDispatch r) (fun _ => False) (start r) (events r recv) (afterSecond r) :=
    .cons (.inl (first r recv)) (.cons (.inl absent)
      (.cons (.inl (second r recv)) (.cons (.inl present) .nil)))
  have inputs : ∀ step ∈ events r recv, Inputs {} (· = target) (start r) step.event := by
    intro step mem
    simp only [events,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨rfl,getA _ _⟩
    · exact ⟨rfl,.own _⟩
    · exact ⟨rfl,getA _ _⟩
    exact ⟨rfl,.own _⟩
  obtain ⟨checked,_,plans,_⟩ := Nested.ecma_histories run inputs (targets r)
  exact ⟨run,checked,plans _ (outer r)⟩

end Checks.CallableAuditHistory
