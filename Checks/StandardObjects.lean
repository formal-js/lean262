import Ecma262.Runtime.StandardObjects

namespace Checks.StandardObjects
open Ecma262 Ecma262.Runtime Ecma262.Runtime.StandardObjects

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

variable {r : Realm} {o fn : ObjectId} {h : Heap}

/-- The radix parameter is optional on both Number and BigInt. The
length override in Number.prototype.toString is local to that method. -/
theorem bigInt_heading :
    bigIntPrototypeMethods.map (fun m => (m.1,m.2.length)) =
      [(lit "toLocaleString",0),(lit "toString",0),(lit "valueOf",0)] ∧
    (params 0 1 (some 1)).length = 1 := by decide +kernel

theorem install_bigint_matches_headings (r : Realm) :
    installBigInt r = (do
      installFunction r r.bigintConstructor .bigintCtor r.functionProto 1 (lit "BigInt")
      Program.issue (.newIntrinsic r.bigintProto {base := Ordinary.create (some r.objectProto)})
      installMethods r r.bigintConstructor [(lit "asIntN",2,.bigintAsIntN),(lit "asUintN",2,.bigintAsUintN)]
      installData r.bigintConstructor (key "prototype") (.object r.bigintProto) false false
      installData r.bigintProto (key "constructor") (.object r.bigintConstructor)
      let codes := [Builtin.localeFormat .bigint,.bigintString,.bigintValue]
      installMethods r r.bigintProto (bigIntPrototypeMethods.zipWith
        (fun pair code => (pair.1,pair.2.length,code)) codes)
      installTag r r.bigintProto (lit "BigInt")) := rfl

theorem method_lengths (r : Realm) :
    ((methods r).flatMap Prod.snd).length = 422 ∧
    (methods r).all (fun row => row.2.all fun m => m.2.length ≤ 7) = true := by
  constructor <;> rfl

theorem numbers_are_integral :
    (List.range 8).all (fun n => (Number.ofInt n).isIntegral) = true := by decide +kernel

/-- Including the exceptional lengths in Date, Math and other headings. -/
theorem integral_method_lengths (r : Realm) :
    ∀ row ∈ methods r, ∀ m ∈ row.2, (Number.ofInt m.2.length).isIntegral = true := by
  intro row member m entry
  have small := List.all_eq_true.mp (List.all_eq_true.mp (method_lengths r).2 row member) m entry
  apply List.all_eq_true.mp numbers_are_integral
  exact List.mem_range.mpr (Nat.lt_succ_of_le (of_decide_eq_true small))

theorem constructors_are_integral :
    Constructors.all (fun i => (Number.ofInt (constructorLength i)).isIntegral) = true := by
  decide +kernel

theorem globals_default (r : Realm) (op : GlobalFunction) (args : List Value) (n : Nat) :
    globalCall r op (args ++ List.replicate (n - args.length) .undefined) = globalCall r op args := by
  cases op <;> simp only [globalCall,default_values]

theorem globals_ignore_surplus (r : Realm) (op : GlobalFunction) (args extra : List Value)
    (enough : (if op = .parseInt then 2 else 1) ≤ args.length) :
    globalCall r op (args ++ extra) = globalCall r op args := by
  have first : 0 < args.length := by split at enough <;> omega
  cases op <;> simp only [globalCall,argument,List.getElem?_append_left first]
  have second : 1 < args.length := by simpa [Nat.lt_iff_add_one_le] using enough
  rw [List.getElem?_append_left second]

theorem default_undefined_is_absent (args : List Value) :
    (parameter args args.length).value = (parameter (args ++ [.undefined]) args.length).value ∧
    (parameter args args.length).present ≠ (parameter (args ++ [.undefined]) args.length).present := by
  simp [parameter,argument]

theorem nonconstructible_function (r : Realm) (op : Builtin)
    (notCtor : op.constructible = false) (notDefault : explicitConstructor op = false)
    (recv : Value) (args : List Value) (fn target : ObjectId) (stack : ContextStack) :
    let c := builtinCell r op (some r.functionProto)
    ((runtimeDispatch r).body stack fn c (.call recv args)).isSome = true ∧
      (runtimeDispatch r).body stack fn c (.construct args target) = none ∧
      c.base.own (key "prototype") = none := by
  intro c
  refine ⟨rfl,?_,rfl⟩
  apply Option.not_isSome_iff_eq_none.mp
  rw [constructor_dispatch (code := op) (r := r) r _ _ _ rfl rfl,notCtor,notDefault,Bool.or_false,Bool.and_false]
  decide

/-- Throwing unconditionally when constructed does not make Symbol
or BigInt nonconstructible. The body distinguishes this from Call. -/
theorem throwing_constructors (r : Realm) (fn nt : ObjectId) (args : List Value) :
    (builtinCell r .bigintCtor (some r.functionProto)).constructor = true ∧
    (builtinCell r .symbolCtor (some r.functionProto)).constructor = true ∧
    builtinConstruct r fn .bigintCtor args nt = some (.raise .typeError) ∧
    builtinConstruct r fn .symbolCtor args nt = some (.raise .typeError) := by
  repeat' first | constructor | rfl

theorem get_tag (caller r : Realm) (legacy : Bool) (fresh : h.objects fn = none)
    (different : fn ≠ r.throwTypeError) :
    ∃ h', Runs (runtimeDispatch caller) h
      (createBuiltinFunction r (.iteratorEager .getTag) 0 (key "[Symbol.toStringTag]") (some (lit "get"))
        (legacyUnprefixed := legacy)) h' (.ok fn) ∧
      FunctionAt r h' fn ⟨lit "[Symbol.toStringTag]",some (lit "get")⟩ 0 r.functionProto false false ∧
      own h' fn (key "name") = some (metadata (.string (lit "get [Symbol.toStringTag]"))) := by
  let a : FunctionName := ⟨lit "[Symbol.toStringTag]",some (lit "get")⟩
  let s := lit "get [Symbol.toStringTag]"
  let op := Builtin.iteratorEager .getTag
  refine ⟨_,create_function caller r op r.functionProto a s 0 legacy rfl fresh,
    initialized_function r op r.functionProto a s 0 legacy rfl (by decide +kernel) different,?_⟩
  simp only [own,initialized,Heap.get_set]
  rfl

/-- Function.prototype.bind preserves a target length of +Infinity.
The newly allocated bound function copies constructibility but does
not acquire an own prototype, even on this constructible path. -/
def infiniteTarget (r : Realm) : Cell :=
  let c := builtinCell r .functionCtor (some r.functionProto)
  let base := c.base.put lengthKey (metadata (.number (.inf false)))
  {c with base := base.put (key "name") (metadata (.string (lit "F")))}

theorem bound_infinity (r : Realm) {target : ObjectId} (recv : Value) (args : List Value)
    (live : h.objects target = some (infiniteTarget r)) (fresh : h.objects fn = none) :
    ∃ h' c, Runs (runtimeDispatch r) h (functionBind (.object target) recv args) h'
      (.ok (.object fn)) ∧ FunctionInstance h' fn c ∧ c.constructor = true ∧
      c.base.own lengthKey = some (metadata (.number (.inf false))) ∧
      c.base.own (key "prototype") = none := by
  have ne : target ≠ fn := by rintro rfl; rw [live] at fresh; contradiction
  let c : Cell := {base := Ordinary.create (some r.functionProto),flavor := .bound target recv args,
                    callable := true,constructor := true}
  let p := metadata (.number (.inf false))
  let q := metadata (.string (lit "F"))
  let sized := {c with base := c.base.put lengthKey p}
  let named := {sized with base := sized.base.put (key "name") (metadata (.string (lit "bound F")))}
  let h₁ := h.set fn c
  let h₂ := h₁.set fn sized
  let h₃ := h₂.set fn named
  have old₁ : h₁.objects target = some (infiniteTarget r) := (Heap.get_other _ _ _ _ ne).trans live
  have old₂ : h₂.objects target = some (infiniteTarget r) := (Heap.get_other _ _ _ _ ne).trans old₁
  have old₃ : h₃.objects target = some (infiniteTarget r) := (Heap.get_other _ _ _ _ ne).trans old₂
  have new₁ : h₁.objects fn = some c := Heap.get_set _ _ _
  have new₂ : h₂.objects fn = some sized := Heap.get_set _ _ _
  have new₃ : h₃.objects fn = some named := Heap.get_set _ _ _
  refine ⟨h₃,named,?_,⟨new₃,rfl,⟨lit "bound F",rfl⟩,?_⟩,rfl,rfl,rfl⟩
  · refine .step (.read live) (.step (.invoke live (body := .done (some r.functionProto)) rfl .done)
      (.step (.read live) (.step (.alloc fresh) ?_)))
    refine .step (.invoke old₁ (body := .done (some p)) rfl .done) ?_
    refine .step (.invoke old₁ (body := ordinaryGet target lengthKey (.object target)) rfl
      (.step (.invoke old₁ (body := .done (some p)) rfl .done) .done)) ?_
    refine .step (.invoke new₁ (body := saveChange fn c (true,sized.base))
      rfl (.step (.write new₁) .done)) ?_
    have namedGet : Executes (runtimeDispatch r) h₂
        (.invoke target (.get (key "name") (.object target))) h₂ (.ok (.string (lit "F"))) := by
      refine .invoke old₂ (body := ordinaryGet target (key "name") (.object target)) rfl ?_
      exact .step (.invoke old₂ (body := .done (some q)) rfl .done) .done
    refine .step namedGet ?_
    refine .step (.string (by decide +kernel)) (.step (.read new₂) ?_)
    exact .step (.invoke new₂ (body := saveChange fn sized (true,named.base))
      rfl (.step (.write new₂) .done)) .done
  · exact ⟨rfl,⟨_,old₃,rfl⟩,Number.inf false,.inl rfl,rfl⟩

/-- Alias sites are deliberately exempt from the rule deriving a
method's name from its property key. -/
theorem set_alias (r : Realm) : methodName r r.setProto (lit "keys") = lit "values" := by
  simp [methodName]

theorem same_identity_alias (r : Realm) (opts : Options) (props : functionProperties r h opts) :
    ∃ fn, pointsTo h r.setProto (key "keys") fn ∧ pointsTo h r.setProto (key "values") fn := by
  exact props.2.2.2.1 (r.setProto,key "keys",r.setProto,key "values") (by simp [aliases])

theorem weak_and_global_options (r : Realm) :
    .SharedArrayBuffer ∉ (SharedAccess.nonconcurrent false).bindings ∧
    (globalConstructors r .concurrent).length = Intrinsic.constructors.length ∧
    .SharedArrayBuffer ∈ Constructors := by
  refine ⟨?_,rfl,?_⟩ <;> decide +kernel

/-- MakeConstructor allocates the paired prototype and installs both
links. Prior length and name are preserved by the new property. -/
theorem ordinary_instance (r : Realm) (slots : FunctionSlots) (name : JSString)
    (plain : slots.classConstructor = false)
    (notGen : slots.code.symbol ≠ some .GeneratorBody)
    (notAsyncGen : slots.code.symbol ≠ some .AsyncGeneratorBody)
    (fresh : h.objects o = none)
    (live : h.objects fn = some {
      base := ((Ordinary.create (some r.functionProto)).put lengthKey
        (metadata (.number (.ofInt (expectedArgumentCount slots.params))))).put
          (key "name") (metadata (.string name))
      realm := some r, callable := true, flavor := .function slots}) :
    ∃ h' cell, Runs (runtimeDispatch r) h (makeConstructor r fn) h' (.ok ()) ∧
      FunctionInstance h' fn cell ∧ cell.constructor = true ∧
      pointsTo h' fn (key "prototype") o ∧ pointsTo h' o (key "constructor") fn := by
  have ne : o ≠ fn := by rintro rfl; rw [live] at fresh; contradiction
  let b := ((Ordinary.create (some r.functionProto)).put lengthKey
    (metadata (.number (.ofInt (expectedArgumentCount slots.params))))).put
      (key "name") (metadata (.string name))
  let ctor : Cell := {base := b, realm := some r, callable := true, constructor := true, flavor := .function slots}
  let proto := ordinaryWithSlots (some r.objectProto) []
  let linked := {proto with base := proto.base.put (key "constructor") ⟨.data (.object fn) true,false,true⟩}
  let complete := {ctor with base := b.put (key "prototype") ⟨.data (.object o) true,false,false⟩}
  let h₁ := h.set fn ctor
  let h₂ := h₁.set o proto
  let h₃ := h₂.set o linked
  let h₄ := h₃.set fn complete
  have free : h₁.objects o = none := (Heap.get_other _ _ _ _ ne).trans fresh
  have allocated : h₂.objects o = some proto := Heap.get_set _ _ _
  have visible : h₃.objects fn = some ctor := by
    simp only [h₃,h₂,h₁,Heap.get_other _ _ _ _ ne.symm,Heap.get_set]
  have object : h₄.objects fn = some complete := Heap.get_set _ _ _
  have result : h₄.objects o = some linked := (Heap.get_other _ _ _ _ ne).trans (Heap.get_set _ _ _)
  refine ⟨h₄,complete,?_,⟨object,rfl,⟨name,rfl⟩,?_⟩,rfl,?_,?_⟩
  · refine .step (.read live) (.step (.write live) (.step (.alloc free) ?_))
    refine .step (.invoke allocated (body := saveChange o proto (true,linked.base))
      rfl (.step (.write allocated) .done)) ?_
    exact .step (.invoke visible (body := saveChange fn ctor (true,complete.base))
      rfl (.step (.write visible) .done)) .done
  · have notYield : (slots.code.symbol == some .GeneratorBody ||
        slots.code.symbol == some .AsyncGeneratorBody) = false := by simp [notGen,notAsyncGen]
    change (some r).isSome = true ∧ complete.base.own lengthKey = _ ∧ _
    refine ⟨rfl,rfl,?_,?_⟩
    · simp [notYield]
    · refine ⟨o,linked,result,rfl,?_,?_,fun _ => rfl⟩
      · rw [plain]; rfl
      · simp [notYield]
  · exact ⟨true,false,false,by rw [own,object]; rfl⟩
  · exact ⟨true,false,true,by rw [own,result]; rfl⟩

end Checks.StandardObjects
