module

public import Ecma262.Runtime.Uint8Audit.Static
public import Ecma262.Runtime.Uint8Audit.Hex
public import Ecma262.Runtime.Uint8Audit.Shared
public import Ecma262.Runtime.Uint8Audit.Progress

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Uint8 TypedConstructors
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {fn o id buf opt : ObjectId}
  {s : JSString}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem allocated_contents (h : Heap) (r : Realm) (o buf : ObjectId) (xs : Memory.Bytes)
    (ne : o ≠ buf) :
    (allocated h r o buf xs).objects o = some
      (instanceCell (r.typedProto .u8) (fixedTypedArray buf .u8 0 xs.length)) ∧
    (allocated h r o buf xs).objects buf = some (BufferConstructors.filled r.arrayBufferProto
      {data := some (.localBytes xs),byteLength := xs.length}) :=
  ⟨(Heap.get_other _ _ _ _ ne).trans (finished_view ..),Heap.get_set ..⟩

theorem Linked.refused (link : Linked r h .fromHex fn) (p : Prototypes r h) (recv : Value)
    (good : (Uint8.fromHex s).syntaxError = false) (fresh : h.objects o = none)
    (unused : (staged h r .u8 o).objects buf = none)
    (no : ¬Permitted dispatch (enter h r fn) r o buf (Uint8.fromHex s).bytes.length)
    (error : (requested h r o buf).objects id = none) :
    Runs dispatch h (call (.object fn) recv [.string s])
      ((requested h r o buf).set id (errorCell (r.errorProto (.native .rangeError))))
      (.error (.thrown (.object id))) := by
  have inner := (p.entered fn).refused good fresh unused no
  exact link.call_iff.mpr (withContext_restores _ _ _ _ _ _ (inner.expose_fault r error))

theorem Linked.bad_base64 (link : Linked r h .fromBase64 fn) (recv : Value)
    (invalid : (Uint8.fromBase64 s .standard .loose).syntaxError = true)
    (blank : h.objects opt = none) (error : (h.set opt defaultObj).objects id = none) :
    Runs dispatch h (call (.object fn) recv [.string s])
      ((h.set opt defaultObj).set id (syntaxCell r)) (.error (.thrown (.object id))) := by
  apply link.throws (final := ((enter h r fn).set opt defaultObj).set id (syntaxCell r))
  exact static64 (defaults (id := opt) blank) (reject invalid error)

end Ecma262.Runtime.Uint8Audit
