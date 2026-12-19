module

public import Ecma262.Runtime.StandardConstructors.Generic.Special

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors.Generic
open StandardObjects ArrayFn
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h final : Heap} {o fresh cb methodId : ObjectId} {fn c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
  {n : Nat} {w : Bool}


inductive Supported : Builtin → Prop where
  | method (op : ArrayMethod) : Supported (.array op)
  | iter (kind : Collections.IterKind) : Supported (.arrayIter kind)
  | sort (copy : Bool) : Supported (.sort false copy)
  | string : Supported .arrayToString

/-- The ordinary Array method table plus the six string-keyed methods
installed separately by installArray. The iterator alias is handled below. -/
def catalog : List (JSString × Nat × Builtin) :=
  (arrayMethods.map fun row => (row.1,row.2.1,.array row.2.2)) ++ [
    (lit "entries",0,.arrayIter .pair), (lit "keys",0,.arrayIter .key),
    (lit "sort",1,.sort false false), (lit "toSorted",1,.sort false true),
    (lit "toString",0,.arrayToString), (lit "values",0,.arrayIter .value)]

def signatures := catalog.map (fun row => (row.1,row.2.1))

theorem all_headings :
    (signatures.map Prod.fst).Nodup ∧ signatures.length = 38 ∧
    ∀ m ∈ headings, (m.1,m.2.length) ∈ signatures := by decide +kernel

theorem supported {name : JSString} {len : Nat} {op : Builtin}
    (row : (name,len,op) ∈ catalog) : Supported op := by
  rcases List.mem_append.mp row with m|m
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp m
    cases eq; exact .method _
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with eq|eq|eq|eq|eq|eq <;> cases eq <;> constructor

/-- An own writable length for five mutators, a single in-range
index for with, and a transferred join for toString. -/
def specimen (cb : ObjectId) : Builtin → Cell
  | .array .replaceAt => sized 1 false
  | .array .splice | .array .push | .array .unshift | .array .pop | .array .shift => sized 0 true
  | .arrayToString => joined cb
  | _ => receiverCell

theorem ordinary_shape (cb : ObjectId) (op : Builtin) :
    (specimen cb op).flavor = .ordinary ∧ (specimen cb op).typedArray = none ∧
    (specimen cb op).base.prototype = none := by
  unfold specimen; split <;> exact ⟨rfl,rfl,rfl⟩

theorem nonArray {op : Builtin} (found : h.objects o = some (specimen cb op)) :
    Runs (ecmaDispatch caller opts host policy) h (isArray (.object o)) h (.ok false) := by
  obtain ⟨kind,plain,_⟩ := ordinary_shape cb op
  refine .step (.invoke found (body := .done false) ?_ .done) .done
  simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]

theorem works (chosen : Sort.Policy) (methodId : ObjectId) {op : Builtin} (valid : Supported op)
    (found : h.objects o = some (specimen cb op)) (callback : h.objects cb = some fn)
    (owner : fn.realm = some r) (code : fn.flavor = .builtin (.array .join)) (ok : fn.callable = true)
    (free : h.objects fresh = none) :
    ∃ args last v, Runs (ecmaDispatch caller opts host (some chosen)) h
      (builtinCall r methodId op (.object o) args opts) last (.ok v) := by
  cases valid with
  | iter kind => exact ⟨[],_,_,iterators r o kind free⟩
  | sort copy => exact ⟨[],_,_,sorted r chosen copy found free⟩
  | string => exact ⟨[],_,_,stringified r found callback owner code ok⟩
  | method op =>
    by_cases prev : op ∈ methodsUsed
    · have old : specimen cb (.array op) = receiverCell := by
        cases op <;> first | rfl | exact False.elim (by revert prev; decide)
      rw [old] at found
      exact ⟨_,_,_,programs r methodId op prev found callback ok free⟩
    cases op <;> try exact False.elim (prev (by decide))
    case concat => exact ⟨[],_,_,Generic.concat r found free⟩
    case push => exact ⟨[.undefined],_,_,insert_one r false found .undefined⟩
    case unshift => exact ⟨[.undefined],_,_,insert_one r true found .undefined⟩
    case pop => exact ⟨[],_,_,drop_empty r false found⟩
    case shift => exact ⟨[],_,_,drop_empty r true found⟩
    case slice => exact ⟨[],_,_,sliced r found free⟩
    case splice => exact ⟨[],_,_,spliced r found free⟩
    case flat => exact ⟨[],_,_,flatten r false found callback ok free⟩
    case flatMap => exact ⟨[.object cb],_,_,flatten r true found callback ok free⟩
    case replaceAt => exact ⟨[.undefined,.undefined],_,_,replacement r found free .undefined⟩

/-- A normal public invocation with an ordinary receiver, a callable
join available as callback, and a free allocation address. In particular
this does not quantify over arbitrary receiver contents or arguments. -/
theorem transferred (chosen : Sort.Policy) {op : Builtin} (valid : Supported op)
    (found : h.objects o = some (specimen cb op)) (callback : h.objects cb = some fn)
    (owner : fn.realm = some r) (code : fn.flavor = .builtin (.array .join)) (ok : fn.callable = true)
    (free : h.objects fresh = none)
    (method : h.objects methodId = some c) (realm : c.realm = some r)
    (tag : c.flavor = .builtin op) (callable : c.callable = true) :
    let d := ecmaDispatch caller opts host (some chosen)
    Runs d h (isArray (.object o)) h (.ok false) ∧
    ∃ args last v, Runs d h (call (.object methodId) (.object o) args) last (.ok v) := by
  obtain ⟨args,last,v,run⟩ := works (caller := caller) (opts := opts) (host := host)
    (h := pushed r h methodId) chosen methodId valid found callback owner code ok free
  exact ⟨nonArray found,args,_,v,lift method realm tag callable run⟩

theorem iterator_alias {options : StandardObjects.Options} (initial : functionProperties r h options) :
    pointsTo h r.arrayProto (key "values") r.arrayValues ∧
    pointsTo h r.arrayProto (.sym r.iteratorSymbol) r.arrayValues := by
  have main := initial.2.2.2.2.2.2.2.1
  obtain ⟨id,iter,values⟩ := initial.2.2.2.1
    (r.arrayProto,.sym r.iteratorSymbol,r.arrayProto,key "values")
    (by simp [aliases])
  refine ⟨main,?_⟩
  obtain ⟨_,_,_,one⟩ := main
  obtain ⟨_,_,_,two⟩ := values
  change own h r.arrayProto (key "values") = _ at two
  rw [one] at two
  cases two
  exact iter


end Ecma262.Runtime.StandardConstructors.Generic
