module

public import Ecma262.Runtime.HostLayer.Guard
public import Ecma262.Runtime.Object

@[expose] public section

namespace Ecma262.Runtime

/-- A host exotic can define the essential internal methods. It cannot
replace the IsArray test or the traversal in OrdinarySetPrototypeOf.
Call and Construct exist only on the corresponding function objects.
An unsupported use must have an explicit throwing algorithm. A missing
entry is a gap, not an implicit JavaScript exception. -/
def Host.exoticBody (host : Host) (stack : ContextStack) (o : ObjectId) (c : Cell) :
    Method α → Option (Program α)
  | .isArray => some (.done false)
  | .protoCycle target =>
    if host.ordinaryGetPrototypeOf o then some (protoCycle o c target)
    else some (.done (decide (o = target)))
  | .getProto =>
    if host.ordinaryGetPrototypeOf o then some (.done c.base.prototype)
    else (host.methods stack o c .getProto).map HostLayer.checked
  | .call recv args =>
    if c.callable then (host.methods stack o c (.call recv args)).map HostLayer.checked else none
  | .construct args target =>
    if c.constructor && c.callable then
      (host.methods stack o c (.construct args target)).map HostLayer.checked
    else none
  | m => (host.methods stack o c m).map HostLayer.checked

end Ecma262.Runtime
