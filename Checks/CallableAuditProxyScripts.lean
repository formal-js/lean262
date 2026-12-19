import Checks.CallableAuditProxy

namespace Checks.CallableAuditProxyScripts
open Ecma262 Ecma262.Runtime
open Checks.CallableAuditProxy
open Checks.CallableAudit (keyC)
open Checks.CallableAuditHistory (keyA target)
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

private def successful (k : Key) : Bool :=
  match Runner.normal (run (RealmLayout.realm policies) k) with
  | some (.ok true,some a,none) => decide (a = unlocked)
  | _ => false

private def denied (k : Key) : Bool :=
  match run (RealmLayout.realm policies) k with
  | .ok ⟨h,.ok (.error (.thrown (.object err)),some a,none),_,_⟩ =>
    decide (a = unlocked) && (h.objects err).any fun c =>
      c.errorData && c.base.prototype == some ((RealmLayout.realm policies).errorProto (.native .typeError))
  | _ => false

#guard successful keyC
#guard denied keyA
#guard denied keyB

private def inspect (m : Method α) (expect : Outcome α → Bool) : Bool :=
  let r := RealmLayout.realm policies
  match Runner.evaluate (ecmaDispatch r) 64 {} (start r) (invoke proxy m) with
  | .error _ => false
  | .ok ⟨h,out,_,_⟩ => expect out && (h.objects target).any fun c => (c.base.own keyC).isNone

private def mismatch : Outcome α → Bool
  | .error (.fault .typeError) => true
  | _ => false

-- The trap deletes C before returning true. Get and Set must still
-- compare the result or requested value with frozen B, whose value is null.
#guard inspect (.get keyB .undefined) mismatch
#guard inspect (.set keyB .undefined .undefined) mismatch
#guard inspect (.set keyB .null .undefined) (fun out => match out with | .ok true => true | _ => false)

private def source (s : String) : SourceText :=
  .points (s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩)

private def endsTrue (s : String) : Bool :=
  match Runner.normal (Runner.runSource policies (source s) 200000 20000) with
  | some (.ok (.normal (some (.boolean true)))) => true
  | _ => false

private def pre := "let t={A:null,C:null}; Object.preventExtensions(t); let p=new Proxy(t,{deleteProperty(){return delete t.C}}); "
#guard endsTrue (pre ++ "let err;try{delete p.A}catch(e){err=e} err instanceof TypeError && !('C' in t) && 'A' in t && delete p.C")

end Checks.CallableAuditProxyScripts
