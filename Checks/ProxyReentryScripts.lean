import Checks.ProxyReentry
import Ecma262.Runtime.Runner.Frontend

namespace Checks.ProxyReentry
open Ecma262 Ecma262.Runtime
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def policies : RealmLayout.Policies where
  web := ⟨false,fun _ => false⟩
  roundUp := fun _ _ => false
  localeFormatPolicy := {date := fun _ _ => JSString.empty}
  mathPolicy := ⟨fun _ _ _ => Number.zero,fun a _ _ => Ecma262.Runtime.MathInput.zero_allowed a⟩
  power := fun _ _ => Number.zero

private def source (s : String) : SourceText :=
  .points (s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩)

private def endsTrue (s : String) : Bool :=
  match Runner.normal (Runner.runSource policies (source s) 200000 20000) with
  | some (.ok (.normal (some (.boolean true)))) => true
  | _ => false

/-- The handler lookup revokes the proxy. The in-progress operation
still returns the frozen key. The next probe must throw. -/
private def revoking :=
  "let t=Object.freeze({A:null}), h={}, pair=Proxy.revocable(t,h), p=pair.proxy; " ++
  "Object.defineProperty(h,'ownKeys',{get:pair.revoke}); " ++
  "let closed=!Object.isExtensible(p), old=Object.getOwnPropertyDescriptor(p,'A'); " ++
  "let keys=Reflect.ownKeys(p), err; try{Object.getOwnPropertyDescriptor(p,'A')}catch(e){err=e} " ++
  "closed && !old.configurable && keys.length===1 && keys[0]==='A' && err instanceof TypeError"

/-- Target state for the compatibility check precedes descriptor conversion.
The conversion freezes the target but its original descriptor was configurable. -/
private def convert :=
  "let t={A:1},p=new Proxy(t,{getOwnPropertyDescriptor(){return {configurable:true," ++
  "get value(){Object.freeze(t);return 2}}}}); " ++
  "let d=Object.getOwnPropertyDescriptor(p,'A'); d.value===2 && d.configurable && Object.isFrozen(t) && t.A===1"

/-- A key-list conversion deletes the only configurable key from a
non-extensible target before the algorithm reads the target key list. -/
private def keyList :=
  "let t=Object.preventExtensions({A:1}), p=new Proxy(t,{ownKeys(){return {get length(){delete t.A;return 0}}}}); " ++
  "Reflect.ownKeys(p).length===0 && !('A' in t)"

#guard endsTrue revoking
#guard endsTrue convert
#guard endsTrue keyList
end Checks.ProxyReentry
