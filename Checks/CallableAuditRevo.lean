import Ecma262.Runtime.CallableAudit.RevoHistory
import Checks.CallableAuditProxy
namespace Checks.CallableAuditRevo
open Ecma262 Ecma262.Grammar Ecma262.Runtime Runtime.Invariants
open Runtime.InvariantAudit
open Checks.Arrow (lp rp arrow params supplemental)
open Runtime.CallableAudit Runtime.InvariantAudit.Inherited
open Checks.CallAudit (dot c)
open Checks.ClassSyntax (MatchNT className)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open Checks.CallableAudit (memberC self selfMember del keyC)
open Runtime.CallableAudit.Revocation Runtime.CallableAudit.Traps Runtime.CallableAudit.Nested
open Checks.CallableAuditHistory (target getterId setterId scope keyA arrowCell)
open Checks.CallableAuditProxy (proxy handler unlocked frozen hook keyB)
def orTok : Token := {text := [124,124]}
def b : Token := {text := [66]}
def name : JSString := ⟨[66],by decide⟩

def memberB : MatchNT .MemberExpression [self,dot,b] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [self,dot,b]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  exact selfMember (rest := dot :: b :: rest) (.word rfl
    (.token (Checks.ASI.SourceCheck.letter 66 rfl .done) .done))

def rhs : MatchNT .AssignmentExpression [self,dot,b,orTok,del,self,dot,c] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [self,dot,b,orTok,del,self,dot,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2 prefixRule [self,dot,b,orTok,del,self,dot,c] leaving rest
  refine Derivation.call (part := [self,dot,b,orTok,del,self,dot,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  let more := orTok :: del :: self :: dot :: c :: rest
  refine Derivation.call (part := [self,dot,b]) (ts := more) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := orTok) rfl ?_)
  · iterate 14 prefixRule [self,dot,b] leaving more
    exact memberB (rest := more) .done
  iterate 10 prefixRule [del,self,dot,c] leaving rest
  refine Derivation.call (part := [del,self,dot,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := del) rfl ?_) rfl .done
  iterate 4 prefixRule [self,dot,c] leaving rest
  exact memberC (rest := rest) .done

/-- A generated grammar witness for () => this.B || delete this.C. -/
def src := [lp,rp,arrow,self,dot,b,orTok,del,self,dot,c]
def actual : Parse {} .ArrowFunction [.on .In] src := by
  refine Derivation.call (part := src) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := params) (ts := [arrow,self,dot,b,orTok,del,self,dot,c])
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
  · refine Derivation.call (part := params) (ts := [arrow,self,dot,b,orTok,del,self,dot,c]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .word (t := lp) rfl (.word (t := rp) rfl .done)
  · refine Derivation.call (part := [self,dot,b,orTok,del,self,dot,c]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl ?_) rfl .done
    refine Derivation.call (part := [self,dot,b,orTok,del,self,dot,c]) (ts := []) (r := ⟨[],_,.always⟩)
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


def right (r : Realm) : Evaluation := asValue (unary r .delete (member r className))

theorem compiles (r : Realm) (scope : EnvId) :
    compileFunction r (slots scope) {} = .ok (code (returns r (cascade r name (right r)))) := by rfl

theorem concise (scope : EnvId) : Concise (slots scope) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩



def getter : Property := ⟨.accessor (some getterId) none,true,false⟩
def propertyC (allow : Bool) : Property := ⟨.data .null true,true,allow⟩

def subject (r : Realm) (allow : Bool) : Cell :=
  {arrowCell r (slots scope) with
    base := ((((Ordinary.create none).put keyA frozen).put keyB getter).put keyC (propertyC allow)).preventExtensions}

def methods : Cell :=
  {base := (((((Ordinary.create none).put (key "deleteProperty") hook).put
     (key "get") hook).put (key "set") hook).put (key "has") hook).preventExtensions}

def wrapped (r : Realm) (allow : Bool) :=
  CollectionConstructors.proxyCell target handler (subject r allow)

def start (r : Realm) (allow : Bool) : Heap :=
  {objects := fun i =>
    if i = target then some (subject r allow)
    else if i = getterId then some (ProxyAudit.revoker r proxy)
    else if i = setterId then some (arrowCell r (slots scope))
    else if i = proxy then some (wrapped r allow)
    else if i = handler then some methods
    else none
   envs := fun i => if i = scope then some (.function Checks.CallableAudit.enclosing) else none}

theorem kind (r : Realm) (allow : Bool) : Callable.Kind {} (subject r allow) :=
  .function (s := slots scope) rfl rfl ⟨_,_,rfl,compiles r scope⟩

theorem link (r : Realm) (allow : Bool) : Link {} (start r allow) proxy target handler (subject r allow) := by
  refine ⟨⟨wrapped r allow,rfl,rfl,rfl⟩,?_,rfl,kind r allow,?_,methods,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro obj found
    have same : (start r allow).objects proxy = some (wrapped r allow) := rfl
    rw [same] at found;cases found;exact fun _ => rfl
  intro k prop own
  simp only [subject,Ordinary.preventExtensions,Ordinary.put,Ordinary.create] at own
  split at own
  · cases own;exact True.intro
  split at own
  · cases own;exact ⟨(callable_some _ _).mpr ⟨ProxyAudit.revoker r proxy,rfl,rfl⟩,callable_none _⟩
  split at own
  · cases own;exact True.intro
  contradiction

theorem armed (r : Realm) (allow : Bool) :
    Armed (start r allow) proxy target handler getterId (wrapped r allow) (ProxyAudit.revoker r proxy) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,_,rfl⟩

theorem program (r : Realm) (allow : Bool) :
    Arrow {} (start r allow) proxy target handler getterId setterId (wrapped r allow)
      (ProxyAudit.revoker r proxy) r (slots scope) target name (right r) :=
  ⟨armed r allow,⟨arrowCell r (slots scope),rfl,rfl,rfl,rfl⟩,concise _,compiles r _,
    ⟨Checks.CallableAudit.enclosing,rfl,rfl⟩,subject r allow,none,true,false,rfl,kind r allow,rfl⟩

theorem safe (r : Realm) (allow : Bool) :
    Right {} (ProxyAudit.cleared (start r allow) getterId proxy (ProxyAudit.revoker r proxy) (wrapped r allow))
      target r (right r) := by
  refine ⟨fun _ => False,fun _ => False,.erase _,.stop (c := subject r allow) rfl (.inl (kind r allow)) ?_ rfl,
    fun _ no => no.elim⟩
  intro k
  simp only [subject,Ordinary.preventExtensions,Ordinary.put,Ordinary.create]
  split
  · exact True.intro
  split
  · exact ⟨fun _ no => no.elim,fun _ no => no.elim⟩
  split <;> exact True.intro

theorem route (caller r : Realm) (allow : Bool) (q : Attempt α) :
    Route (ecmaDispatch caller) caller (start r allow) proxy target handler getterId setterId q := by
  apply Route.data (handler := methods) (w := false) (e := true) (b := false)
    (link r allow).active rfl rfl rfl _ ((program r allow).callback (safe r allow))
  cases q <;> rfl


def entry (r : Realm) (allow : Bool) (q : Attempt α) :=
  afterSetup (start r allow) r setterId (slots scope) (.object target :: q.arguments) ⟨1⟩ ⟨5⟩
def cut (r : Realm) (allow : Bool) (q : Attempt α) :=
  ProxyAudit.cleared (entry r allow q) getterId proxy (ProxyAudit.revoker r proxy) (wrapped r allow)

theorem capture (caller r : Realm) (allow : Bool) (q : Attempt α) :
    TemplateAudit.Exact (ecmaDispatch caller) (cut r allow q)
      resolveThisBinding (cut r allow q) (.object target) := by
  apply Captured.resolve
  apply captured_clear
  exact Captured.setup (outer := Checks.CallableAudit.enclosing) (concise scope) rfl rfl rfl

def removed (r : Realm) := {subject r true with base := (subject r true).base.remove keyC}

def successful (r : Realm) (q : Attempt α) :=
  {(cut r true q).set target (removed r) with contexts := []}

def failed (r : Realm) (q : Attempt α) :=
  {(cut r false q).set ⟨6⟩ (errorCell (r.errorProto (.native .typeError))) with contexts := []}

theorem trap (caller r : Realm) (q : Attempt α) :
    Runs (ecmaDispatch caller) (start r true) (applyTrap setterId target handler q)
      (successful r q) (.ok (.boolean true)) := by
  apply ((program r true).call_iff (args := .object target :: q.arguments) (recv := .object handler)).mpr
  exact ⟨⟨1⟩,⟨5⟩,_,rfl,rfl,rfl,(delete_body (home := r) (name := className)
    (capture caller r true q) (delete_here (p := propertyC true) (.of_kind rfl (kind r true)) rfl rfl)).run,rfl⟩

theorem response (caller r : Realm) (q : Attempt α) :
    Runs (ecmaDispatch caller) (start r true) (invoke proxy q.method)
      (successful r q) (q.finish caller (removed r).base (.ok (.boolean true))) :=
  (raw_iff (route caller r true q) rfl (kind r true)).mpr ⟨_,_,trap caller r q,rfl,rfl⟩

theorem abrupt (caller r : Realm) (q : Attempt α) :
    Runs (ecmaDispatch caller) (start r false) (invoke proxy q.method) (failed r q)
      (.error (.thrown (.object ⟨6⟩))) ∧ Dead (failed r q) proxy getterId ∧
      (failed r q).objects ⟨6⟩ = some (errorCell (r.errorProto (.native .typeError))) := by
  have trapped : Runs (ecmaDispatch caller) (start r false) (applyTrap setterId target handler q)
      (failed r q) (.error (.thrown (.object ⟨6⟩))) := by
    apply ((program r false).call_iff (args := .object target :: q.arguments) (recv := .object handler)).mpr
    refine ⟨⟨1⟩,⟨5⟩,(cut r false q).set ⟨6⟩ (errorCell (r.errorProto (.native .typeError))),
      rfl,rfl,rfl,?_,rfl⟩
    exact (fixed_body (home := r) (name := className) (capture caller r false q)
      (keep_here (p := propertyC false) (.of_kind rfl (kind r false)) rfl rfl)).mpr ⟨⟨6⟩,rfl,rfl,rfl⟩
  have eff := (route caller r false q).callback.invokes (.object handler) (.object target :: q.arguments) _ _ trapped
  refine ⟨?_,eff.1.dead,rfl⟩
  exact (raw_iff (route caller r false q) rfl (kind r false)).mpr ⟨_,subject r false,trapped,rfl,rfl⟩

theorem outcomes (caller r : Realm) (v : Value) :
    Runs (ecmaDispatch caller) (start r true) (invoke proxy (.get keyC v))
      (successful r (.get keyC v)) (.ok (.boolean true)) ∧
    Runs (ecmaDispatch caller) (start r true) (invoke proxy (.get keyA v))
      (successful r (.get keyA v)) (.error (.fault .typeError)) ∧
    Runs (ecmaDispatch caller) (start r true) (invoke proxy (.set keyA .null v))
      (successful r (.set keyA .null v)) (.ok true) ∧
    Runs (ecmaDispatch caller) (start r true) (invoke proxy (.set keyA .undefined v))
      (successful r (.set keyA .undefined v)) (.error (.fault .typeError)) ∧
    Runs (ecmaDispatch caller) (start r true) (invoke proxy (.has keyC))
      (successful r (.has keyC)) (.ok true) ∧
    Runs (ecmaDispatch caller) (start r true) (invoke proxy (.delete keyC))
      (successful r (.delete keyC)) (.ok true) ∧
    Runs (ecmaDispatch caller) (start r true) (invoke proxy (.delete keyA))
      (successful r (.delete keyA)) (.error (.fault .typeError)) :=
  ⟨response caller r (.get keyC v),response caller r (.get keyA v),response caller r (.set keyA .null v),
   response caller r (.set keyA .undefined v),response caller r (.has keyC),response caller r (.delete keyC),
   response caller r (.delete keyA)⟩

end Checks.CallableAuditRevo
