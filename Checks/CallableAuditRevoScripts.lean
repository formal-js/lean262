import Checks.CallableAuditRevoDirect

namespace Checks.CallableAuditRevo
open Ecma262 Ecma262.Runtime Runtime.CallableAudit.Traps
open Checks.CallableAuditHistory (target getterId keyA)
open Checks.CallableAudit (keyC)
open Checks.CallableAuditProxy (proxy)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/- The execution tests ask for no host math, power or locale services.
The history theorem and the raw outcome proofs quantify over realms. -/

private def policies : RealmLayout.Policies where
  web := ⟨false,fun _ => false⟩
  roundUp := fun _ _ => false
  localeFormatPolicy := {date := fun _ _ => JSString.empty}
  mathPolicy := ⟨fun _ _ _ => Number.zero,fun a _ _ => Ecma262.Runtime.MathInput.zero_allowed a⟩
  power := fun _ _ => Number.zero

def demo (r : Realm) (q : Attempt α) :
    Program (Outcome α × Outcome (Option Property) × Value × Option Property) := do
  let first ← Program.capture (exposeThrow r (invoke proxy q.method))
  let second ← Program.capture (exposeThrow r (invoke proxy (.own keyC)))
  let again ← call (.object getterId) .undefined []
  return (first, second, again, ← invoke target (.own keyC))

private def typeError (r : Realm) (h : Heap) (id : ObjectId) : Bool :=
  (h.objects id).any fun c =>
    c.errorData && c.base.prototype == some (r.errorProto (.native .typeError))

private def inspect (q : Attempt α) (allow : Bool) (expect : Outcome α → Bool) : Bool :=
  let r := RealmLayout.realm policies
  match Runner.evaluate (ecmaDispatch r) 128 {} (start r allow) (demo r q) with
  | .ok ⟨h,.ok (first,.error (.thrown (.object err)),.undefined,c),_,_⟩ =>
    expect first && (c.isNone == allow) && typeError r h err &&
      match first with
      | .error (.thrown (.object id)) => typeError r h id && id != err
      | .ok _ => true
      | _ => false
  | _ => false

private def threw : Outcome α → Bool
  | .error (.thrown (.object _)) => true
  | _ => false
private def yes : Outcome Bool → Bool
  | .ok true => true
  | _ => false

#guard inspect (.get keyC .undefined) true (fun x => match x with | .ok (.boolean true) => true | _ => false)
#guard inspect (.get keyA .undefined) true threw
#guard inspect (.set keyA .undefined .undefined) true threw
#guard inspect (.set keyA .null .undefined) true yes
#guard inspect (.has keyC) true yes
#guard inspect (.delete keyC) true yes
#guard inspect (.delete keyA) true threw
#guard inspect (.get keyC .undefined) false threw
#guard inspect (.set keyA .null .undefined) false threw
#guard inspect (.has keyC) false threw
#guard inspect (.delete keyC) false threw

private def source (s : String) : SourceText :=
  .points (s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩)

private def endsTrue (s : String) : Bool :=
  match Runner.normal (Runner.runSource policies (source s) 200000 20000) with
  | some (.ok (.normal (some (.boolean true)))) => true
  | _ => false

private def script :=
  "let t={A:null,C:null}; Object.preventExtensions(t); " ++
  "let rec=Proxy.revocable(t,{deleteProperty(){rec.revoke();return delete t.C}}); " ++
  "let p=rec.proxy; let x,y; try{delete p.A}catch(e){x=e} try{p.C}catch(e){y=e} " ++
  "rec.revoke(); x instanceof TypeError && y instanceof TypeError && x!==y && !('C' in t)"

#guard endsTrue script
end Checks.CallableAuditRevo
