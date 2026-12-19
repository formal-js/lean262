module

public import Ecma262.Runtime.RegExpMatchAllAudit.Iteration
public import Ecma262.Runtime.StandardConstructors.Generic.Receivers
public import Ecma262.Runtime.RegExpInstances

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit.Alias
open ReferenceRecords PromiseAudit RegExpReplaceAudit StandardConstructors.Generic
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

def original (carrier execute : ObjectId) (flags : JSString) (writable : Bool) : Cell :=
  {base := ((((Ordinary.create none).put (key "constructor")
    ⟨.data (.object carrier) true,true,true⟩).put (key "exec")
    ⟨.data (.object execute) true,true,true⟩).put (key "flags")
    ⟨.data (.string flags) true,true,true⟩).put (key "lastIndex")
    (RegExpInstances.index .undefined writable)}

def holder (r : Realm) (object : ObjectId) : Cell :=
  {base := (Ordinary.create none).put (.sym r.speciesSymbol) ⟨.data (.object object) true,true,true⟩}

def constructor (r : Realm) :=
  builtFunction r .objectCtor r.functionProto 1 (lit "Object") (lit "Object")

structure Setup (r : Realm) (h : Heap) (obj holderId ctor callback : ObjectId)
    (flags : JSString) (w : Bool) : Prop where
  receiver : h.objects obj = some (original holderId callback flags w)
  parent : h.objects holderId = some (holder r ctor)
  selected : h.objects ctor = some (constructor r)

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h : Heap} {obj holderId ctor callback fn id : ObjectId}
    {flags : JSString} {w : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Setup.enter (a : Setup r h obj holderId ctor callback flags w) (fn : ObjectId) :
    Setup r (entered r fn h) obj holderId ctor callback flags w :=
  ⟨a.receiver,a.parent,a.selected⟩

/-- Object as the species constructor returns its object argument. Each
read therefore targets the original receiver, including the setter. -/
theorem Setup.prefix (a : Setup r h obj holderId ctor callback flags w) :
    species dispatch r obj r.regExpConstructor h h (.ok ctor) ∧
    readFlags dispatch r obj h h (.ok flags) ∧
    method dispatch ctor (.construct [.object obj,.string flags] ctor) h h (.ok obj) ∧
    readLength dispatch r obj (key "lastIndex") h h (.ok 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [←run_species]
    exact PromiseAudit.selected
      (readOwn (w := true) (e := true) (config := true) a.receiver rfl rfl rfl)
      (mid := h) (ctor := holderId)
      (readOwn (w := true) (e := true) (config := true) a.parent rfl rfl (by simp [holder,Ordinary.put]))
      ⟨_,a.selected,rfl⟩
  · have read : Runs dispatch h (get obj (key "flags")) h (.ok (.string flags)) :=
      readOwn (w := true) (e := true) (config := true) a.receiver rfl rfl rfl
    exact .inl ⟨_,_,Conventions.method_iff.mp read,rfl,rfl⟩
  · let body : Program ObjectId := do
      requireObject (← ObjectFn.constructor r ctor (some ctor) (.object obj))
    refine ⟨_,active r ctor body,a.selected,rfl,?_⟩
    rw [active,GlobalAudit.restored]
    refine ⟨entered r ctor h,Runs.expose_normal r ?_,rfl⟩
    simp only [body,ObjectFn.constructor,ne_eq,not_true_eq_false,ite_false,reduceCtorEq,or_self]
    exact .done
  · have read : Runs dispatch h (get obj (key "lastIndex")) h (.ok .undefined) :=
      readOwn (w := w) (e := false) (config := false) a.receiver rfl rfl rfl
    exact .inl ⟨_,_,Conventions.method_iff.mp read,.inl ⟨_,.finite 0,⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem create (a : Setup r h obj holderId ctor callback flags true)
    (code : Code r h fn (.regExpMethod .matchAll)) (free : h.objects id = none)
    (ne : id ≠ obj) (s : JSString) :
    let g := h.set obj (RegExpInstances.reset (original holderId callback flags true))
    Runs dispatch h (call (.object fn) (.object obj) [.string s])
      (g.set id (iterator r (slots obj s flags))) (.ok (.object id)) := by
  intro g
  let inside := entered r fn h
  have scene : Setup r inside obj holderId ctor callback flags true := a.enter fn
  obtain ⟨species,read,made,index⟩ := scene.prefix (initial := initial) (opts := opts)
    (host := host) (policy := policy)
  let changed := inside.set obj (RegExpInstances.reset (original holderId callback flags true))
  have setter : writeIndex dispatch obj (.ofInt (0:Nat)) inside changed (.ok ()) := by
    rw [←run_set]
    exact RegExpInstances.reset_success (old := .undefined)
      (RegExpInstances.ecma initial opts host policy) rfl rfl scene.receiver rfl
  rw [matchAll_public code,ArrayPublic.observe]
  refine ⟨changed.set id (iterator r (slots obj s flags)),?_,rfl⟩
  rw [←run_start]
  exact start_ok.mpr ⟨inside,s,_,_,_,_,_,_,_,_,_,⟨rfl,rfl⟩,species,read,made,index,
    by decide,setter,id,(Heap.get_other _ _ _ _ ne).trans free,rfl,rfl⟩

theorem locked (a : Setup r h obj holderId ctor callback flags false)
    (code : Code r h fn (.regExpMethod .matchAll)) (free : h.objects id = none)
    (s : JSString) :
    Runs dispatch h (call (.object fn) (.object obj) [.string s])
      (h.set id (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object id))) := by
  let inside := entered r fn h
  have scene : Setup r inside obj holderId ctor callback flags false := a.enter fn
  obtain ⟨species,read,made,index⟩ := scene.prefix (initial := initial) (opts := opts)
    (host := host) (policy := policy)
  have setter : writeIndex dispatch obj (.ofInt (0:Nat)) inside inside (.error (.fault .typeError)) := by
    rw [←run_set]
    exact RegExpInstances.reset_failure (old := .undefined)
      (RegExpInstances.ecma initial opts host policy) rfl rfl scene.receiver rfl
  have body : Runs dispatch inside (regExpMatchAll r (.object obj) (.string s)) inside
      (.error (.fault .typeError)) :=
    start_error.mpr (.inr ⟨inside,s,⟨rfl,rfl⟩,.inr ⟨_,_,species,.inr ⟨_,_,read,
      .inr ⟨_,_,made,.inr ⟨_,_,index,setter⟩⟩⟩⟩⟩)
  rw [code.call_iff,active,GlobalAudit.restored]
  exact ⟨_,body.expose_fault r (o := id) free,rfl⟩

end Ecma262.Runtime.RegExpMatchAllAudit.Alias
