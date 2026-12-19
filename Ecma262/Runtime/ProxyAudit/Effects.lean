module

public import Ecma262.Runtime.ProxyAudit.Routing
public import Ecma262.Runtime.CallAudit.Core

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open ReferenceRecords
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h final : Heap}

def handler (δ : Dispatch) (a : Trap) (args : List Value) :=
  dispatchCall δ (.object a.fn) (.object a.handler) (.object a.target :: args)

def boolean (δ : Dispatch) (a : Trap) (args : List Value) :=
  followed (handler δ a args) fun x => success (x.toBoolean a.r.options.web)

theorem handler_eq (a : Trap) (args : List Value) :
    run δ (a.run args) = handler δ a args := run_call _ _ _

theorem boolean_eq (a : Trap) (args : List Value) :
    run δ (a.test args) = boolean δ a args := by
  simp only [Trap.test,boolean,Bind.bind,pure,run_bind,handler_eq,run_done]

def guardResult (test : Prop) [Decidable test] (v : α) : Effect α :=
  if test then success v else failure .typeError

def canRead (v : Value) : Option Property → Prop
  | some ⟨.data old false,_,false⟩ => v = old
  | some ⟨.accessor none _,_,false⟩ => v = .undefined
  | _ => True

def canWrite (v : Value) : Option Property → Prop
  | some ⟨.data old false,_,false⟩ => v = old
  | some ⟨.accessor _ none,_,false⟩ => False
  | _ => True

theorem validGet (v : Value) (old : Option Property) :
    Proxy.validGet v old = true ↔ canRead v old := by
  rcases old with _|⟨⟨_,_|_⟩|⟨_|_,_⟩,_,_|_⟩ <;>
    simp [canRead,Proxy.validGet,Value.sameValue]

theorem validSet (v : Value) (old : Option Property) :
    Proxy.validSet v old = true ↔ canWrite v old := by
  rcases old with _|⟨⟨_,_|_⟩|⟨_,_|_⟩,_,_|_⟩ <;>
    simp [canWrite,Proxy.validSet,Value.sameValue]

instance (v : Value) (old : Option Property) : Decidable (canRead v old) :=
  decidable_of_iff _ (validGet v old)
instance (v : Value) (old : Option Property) : Decidable (canWrite v old) :=
  decidable_of_iff _ (validSet v old)

theorem read_eq (a : Trap) (k : Key) (recv : Value) :
    run δ (Proxy.get k recv a) =
      followed (handler δ a [keyValue k,recv]) fun v =>
      followed (method δ a.target (.own k)) fun old => guardResult (canRead v old) v := by
  simp only [Proxy.get,Bind.bind,pure,run_bind,handler_eq,run_invoke]
  congr 1
  funext v
  congr 1
  funext old
  unfold guardResult
  simp only [← validGet]
  cases Proxy.validGet v old <;> first | exact run_done _ | exact run_raise _

theorem write_eq (a : Trap) (k : Key) (v recv : Value) :
    run δ (Proxy.set k v recv a) =
      followed (boolean δ a [keyValue k,v,recv]) fun ok =>
      if ok then followed (method δ a.target (.own k)) fun old =>
        guardResult (canWrite v old) true
      else success false := by
  simp only [Proxy.set,Bind.bind,pure,run_bind,boolean_eq]
  congr 1
  funext ok
  cases ok
  · exact run_done _
  simp only [ite_true,run_bind,run_invoke]
  congr 1
  funext old
  unfold guardResult
  simp only [← validSet]
  cases Proxy.validSet v old <;> first | exact run_done _ | exact run_raise _

def hide (δ : Dispatch) (t : ObjectId) : Option Property → Effect Unit
  | none => success ()
  | some p => if p.configurable then
      followed (method δ t .extensible) fun ext => guardResult (ext = true) ()
    else failure .typeError

theorem hide_eq (t : ObjectId) (old : Option Property) :
    run δ (Proxy.canHide t old) = hide δ t old := by
  rcases old with _|⟨_,_,_|_⟩
  · exact run_done _
  · exact run_raise _
  · simp only [Proxy.canHide,hide,ite_true,Bind.bind,pure,isExtensible,run_bind,run_invoke]
    congr 1
    funext b
    cases b <;> first | exact run_done _ | exact run_raise _

def absent (δ : Dispatch) (t : ObjectId) (k : Key) :=
  followed (method δ t (.own k)) (hide δ t)

theorem has_eq (a : Trap) (k : Key) :
    run δ (Proxy.has k a) = followed (boolean δ a [keyValue k]) fun seen =>
      if seen then success true else followed (absent δ a.target k) fun _ => success false := by
  simp only [Proxy.has,Bind.bind,pure,run_bind,boolean_eq]
  congr 1
  funext seen
  cases seen
  · simp only [Bool.false_eq_true,ite_false,Bool.not_false,ite_true,
      run_bind,run_invoke,hide_eq,run_done,absent,CallAudit.followed_assoc]
  · exact run_done _

theorem delete_eq (a : Trap) (k : Key) :
    run δ (Proxy.delete k a) = followed (boolean δ a [keyValue k]) fun ok =>
      if ok then followed (absent δ a.target k) fun _ => success true else success false := by
  simp only [Proxy.delete,Bind.bind,pure,run_bind,boolean_eq]
  congr 1
  funext ok
  cases ok
  · exact run_done _
  · simp only [ite_true,run_bind,run_invoke,hide_eq,run_done,absent,CallAudit.followed_assoc]


theorem extensible_eq (a : Trap) :
    run δ (Proxy.extensible a) =
      followed (boolean δ a []) fun b =>
      followed (method δ a.target .extensible) fun ext => guardResult (ext = b) ext := by
  simp only [Proxy.extensible,isExtensible,Bind.bind,pure,run_bind,boolean_eq,run_invoke]
  congr 1
  funext b
  congr 1
  funext ext
  cases b <;> cases ext <;> first | exact run_done _ | exact run_raise _

theorem prevent_eq (a : Trap) :
    run δ (Proxy.prevent a) =
      followed (boolean δ a []) fun b =>
      if b then followed (method δ a.target .extensible) fun ext => guardResult (ext = false) true
      else success false := by
  simp only [Proxy.prevent,isExtensible,Bind.bind,pure,run_bind,boolean_eq]
  congr 1
  funext b
  cases b
  · exact run_done _
  simp only [ite_true,run_bind,run_invoke]
  congr 1
  funext ext
  cases ext <;> first | exact run_done _ | exact run_raise _

def stableProto (δ : Dispatch) (t : ObjectId) (p : Option ObjectId) :=
  followed (method δ t .extensible) fun ext =>
    if ext then success ()
    else followed (method δ t .getProto) fun current => guardResult (p = current) ()

theorem check_eq (a : Trap) (p : Option ObjectId) :
    run δ (Proxy.checkProto a p) = stableProto δ a.target p := by
  simp only [Proxy.checkProto,stableProto,isExtensible,Bind.bind,pure,run_bind,run_invoke]
  congr 1
  funext b
  cases b
  · simp only [Bool.false_eq_true,ite_false,run_bind,run_invoke]
    congr 1
    funext q
    by_cases same : p = q <;> simp [same,guardResult,run_done,run_raise]
  · exact run_done _

theorem prototype_eq (a : Trap) :
    run δ (Proxy.getProto a) =
      followed (handler δ a []) fun v =>
      match v with
      | .null => followed (stableProto δ a.target none) fun _ => success none
      | .object p => followed (stableProto δ a.target (some p)) fun _ => success (some p)
      | _ => failure .typeError := by
  simp only [Proxy.getProto,Bind.bind,pure,run_bind,handler_eq,check_eq,run_done]
  congr 1
  funext v
  cases v <;> simp only [asProto,run_done,run_raise,followed_success,followed_failure]

theorem setProto_eq (a : Trap) (p : Option ObjectId) :
    run δ (Proxy.setProto p a) =
      followed (boolean δ a [protoValue p]) fun ok =>
        if ok then followed (stableProto δ a.target p) fun _ => success true else success false := by
  simp only [Proxy.setProto,Bind.bind,pure,run_bind,boolean_eq]
  congr 1
  funext b
  cases b
  · exact run_done _
  · simp only [ite_true,run_bind,check_eq,run_done]

theorem apply_eq (a : Trap) (recv : Value) (args : List Value) :
    run δ (Proxy.applyTrap recv args a) =
      followed (run δ (createArrayFromList a.r args)) fun argList =>
        handler δ a [recv,.object argList] := by
  simp only [Proxy.applyTrap,Bind.bind,run_bind,handler_eq]

theorem construct_eq (a : Trap) (args : List Value) (nt : ObjectId) :
    run δ (Proxy.constructTrap args nt a) =
      followed (run δ (createArrayFromList a.r args)) fun argList =>
      followed (handler δ a [.object argList,.object nt]) fun v =>
        match v with
        | .object o => success o
        | _ => failure .typeError := by
  simp only [Proxy.constructTrap,Bind.bind,pure,run_bind,handler_eq]
  congr 1
  funext argList
  congr 1
  funext v
  cases v <;> first | exact run_done _ | exact run_raise _

end Ecma262.Runtime.ProxyAudit
