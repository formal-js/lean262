module

public import Ecma262.Runtime.StandardObjects

@[expose] public section

namespace Ecma262.Runtime.RealmAudit
open StandardObjects

set_option maxRecDepth 8192

/-- A finite candidate envelope for the two default initial graphs.
No assumption that the graph is contained here is needed: the root
and edge checks below prove containment by induction on reachability. -/
def addresses : List ObjectId :=
  (List.range 129 ++ List.range' 1000 494).map ObjectId.mk

def covered (o : ObjectId) : Bool :=
  decide (o.id < 129 ∨ (1000 ≤ o.id ∧ o.id < 1494))

theorem within {o : ObjectId} (ok : covered o = true) : o ∈ addresses := by
  rcases o with ⟨n⟩
  refine List.mem_map.mpr ⟨n,?_,rfl⟩
  simp only [covered, decide_eq_true_eq] at ok
  simp only [List.mem_append,List.mem_range,List.mem_range',Nat.one_mul]
  exact ok.imp_right fun h => ⟨n-1000, by omega, by omega⟩

/-- A realm contains host policy functions. Compare the owners by
propositional equality on a list of projections, without an equality
test on policies. -/
def owners (r : Realm) (h : Heap) (xs : List ObjectId) : List (Option Realm) :=
  xs.map fun o => match h.objects o with
    | some c => if c.callable then c.realm else some r
    | none => some r

def Owned (r : Realm) (h : Heap) (xs : List ObjectId) : Prop :=
  ∀ o ∈ xs, ∀ c, h.objects o = some c → c.callable = true → c.realm = some r

theorem owned {r : Realm} {h : Heap} {xs : List ObjectId}
    (ok : owners r h xs = xs.map (fun _ => some r)) : Owned r h xs := by
  intro o member c atO callable
  simpa only [atO,callable, ↓reduceIte] using List.map_inj_left.mp ok o member

def fnTest (r : Realm) (h : Heap) (fn : ObjectId) (name : FunctionName) (n : Nat)
    (parent : ObjectId) (constructor async : Bool) : Bool :=
  let cfg := decide (fn ≠ r.throwTypeError)
  match h.objects fn with
  | none => false
  | some c =>
    match c.flavor, c.initialName with
    | .builtin code, some visible =>
      decide (visible.val = name.units ∧
        c.base.prototype = some parent ∧ c.base.extensible = cfg ∧
        c.callable = true ∧ c.constructor = constructor ∧ code.constructible = constructor ∧
        asynchronous code = async ∧ (Number.ofInt n).isIntegral = true ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt n)) cfg) ∧
        c.base.own (key "name") = some (metadata (.string visible) cfg) ∧
        (constructor = false → c.base.own (key "prototype") = none))
    | _, _ => false

variable {r : Realm} {h : Heap} {fn o : ObjectId} {name : FunctionName} {n : Nat}
  {parent : ObjectId} {constructor async : Bool} {k : Key}

theorem fn_sound {xs : List ObjectId} (owning : Owned r h xs) (mem : fn ∈ xs)
    (test : fnTest r h fn name n parent constructor async = true) :
    FunctionAt r h fn name n parent constructor async := by
  unfold fnTest at test
  dsimp only at test
  split at test <;> try contradiction
  rename_i c atFn
  split at test <;> try contradiction
  rename_i code visible flavor initial
  have t := of_decide_eq_true test
  exact ⟨c,atFn,code,visible,visible,flavor,owning _ mem _ atFn t.2.2.2.1,initial,
    ⟨t.1,.inl rfl⟩,t.2⟩

def test (r : Realm) (h : Heap) (fn : ObjectId) (name : FunctionName) (n : Nat)
    (parent : ObjectId) (constructor async : Bool) : Bool :=
  covered fn && fnTest r h fn name n parent constructor async

theorem sound (owning : Owned r h addresses)
    (ok : test r h fn name n parent constructor async = true) :
    FunctionAt r h fn name n parent constructor async :=
  fn_sound owning (within (Bool.and_eq_true_iff.mp ok).1) (Bool.and_eq_true_iff.mp ok).2

def ref (h : Heap) (o : ObjectId) (k : Key) : Option ObjectId :=
  match own h o k with
  | some ⟨.data (.object v) _,_,_⟩ => some v
  | _ => none

theorem ref_sound (ok : ref h o k = some fn) : pointsTo h o k fn := by
  unfold ref at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨_,_,_,by assumption⟩

def methodTest (r : Realm) (h : Heap) (o : ObjectId) (k : Key) (s : JSString) (n : Nat) : Bool :=
  match ref h o k with
  | none => false
  | some fn => test r h fn ⟨s,none⟩ n r.functionProto false
    ((o == r.arrayConstructor && k == key "fromAsync") ||
     (o == r.disposableProto true && k == key "disposeAsync"))

theorem method_sound {s : JSString} (owning : Owned r h addresses)
    (ok : methodTest r h o k s n = true) : method r h o k s n := by
  unfold methodTest at ok
  split at ok <;> try contradiction
  exact ⟨_,ref_sound (by assumption),sound owning ok⟩

def accessorTest (r : Realm) (h : Heap) (a : AccessorSpec) : Bool :=
  match own h a.owner a.property with
  | some ⟨.accessor (some getter) setter,false,true⟩ =>
    test r h getter ⟨a.raw,some (lit "get")⟩ 0 r.functionProto false false &&
    (setter.isSome == a.setter) &&
    setter.all (fun fn => test r h fn ⟨a.raw,some (lit "set")⟩ 1 r.functionProto false false)
  | _ => false

theorem accessor_sound {a : AccessorSpec} (owning : Owned r h addresses)
    (ok : accessorTest r h a = true) : accessor r h a := by
  unfold accessorTest at ok
  split at ok <;> try contradiction
  rename_i getter setter edge
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at ok
  refine ⟨getter,setter,edge,sound owning ok.1.1,ok.1.2,?_⟩
  rintro fn rfl
  exact sound owning ok.2

def aliasTest (h : Heap) (o : ObjectId) (k : Key) (o' : ObjectId) (k' : Key) : Bool :=
  match ref h o k with
  | some fn => decide (ref h o' k' = some fn)
  | _ => false

theorem alias_sound {o' : ObjectId} {k' : Key}
    (ok : aliasTest h o k o' k' = true) : ∃ fn, pointsTo h o k fn ∧ pointsTo h o' k' fn := by
  unfold aliasTest at ok
  split at ok <;> try contradiction
  exact ⟨_,ref_sound (by assumption),ref_sound (of_decide_eq_true ok)⟩

def propertiesTest (r : Realm) (h : Heap) (opts : Options) : Bool :=
  (methods r ++ additionalMethods r opts).all (fun e =>
    e.2.all fun m => methodTest r h e.1 (.str m.1) (methodName r e.1 m.1) m.2.length) &&
  (symbolMethods r).all (fun m => methodTest r h m.1 (.sym m.2.1) m.2.2.1 m.2.2.2) &&
  (accessors r opts).all (accessorTest r h) &&
  (aliases r opts).all (fun p => aliasTest h p.1 p.2.1 p.2.2.1 p.2.2.2) &&
  decide (ref h r.numberConstructor (key "parseFloat") = some (r.globalFunction .parseFloat) ∧
    ref h r.numberConstructor (key "parseInt") = some (r.globalFunction .parseInt) ∧
    ref h r.objectProto toStringKey = some r.objectToString ∧
    ref h r.arrayProto (key "values") = some r.arrayValues ∧
    ref h (r.generatorProto false) (key "next") = some r.generatorNext)

variable {opts : Options}

theorem properties_sound (owning : Owned r h addresses)
    (ok : propertiesTest r h opts = true) : functionProperties r h opts := by
  simp only [propertiesTest,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨ms,syms⟩,acc⟩,als⟩,p,q,x,y,z⟩
  exact ⟨fun e he m hm => method_sound owning (ms e he m hm),
    fun m hm => method_sound owning (syms m hm),
    fun a ha => accessor_sound owning (acc a ha),fun a ha => alias_sound (als a ha),
    ref_sound p,ref_sound q,ref_sound x,ref_sound y,ref_sound z⟩

def intrinsicsTest (r : Realm) (h : Heap) : Bool :=
  Constructors.all (fun i => test r h (i.get r) ⟨(i.binding r).1,none⟩
    (constructorLength i) (constructorParent r i) true false) &&
  Intrinsic.functions.all (fun i => test r h (i.get r) ⟨(i.binding r).1,none⟩
    (if i = .parseInt then 2 else 1) r.functionProto false false) &&
  test r h r.functionProto ⟨JSString.empty,none⟩ 0 r.objectProto false false &&
  test r h r.throwTypeError ⟨JSString.empty,none⟩ 0 r.functionProto false false &&
  [key "caller",key "arguments"].all (fun k => decide (own h r.functionProto k =
    some ⟨.accessor (some r.throwTypeError) (some r.throwTypeError),false,true⟩))

theorem intrinsics_sound (owning : Owned r h addresses)
    (ok : intrinsicsTest r h = true) : intrinsicFunctions r h := by
  simp only [intrinsicsTest,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨ctors,fs⟩,fp⟩,tt⟩,ks⟩
  exact ⟨fun i hi => sound owning (ctors i hi),fun i hi => sound owning (fs i hi),
    sound owning fp,sound owning tt,ks⟩

def linksTest (r : Realm) (h : Heap) : Bool :=
  (own h r.proxyConstructor (key "prototype")).isNone &&
  (prototypePairs r).all (fun p => decide (ref h p.1 (key "prototype") = some p.2 ∧
    (p.1 ≠ r.iteratorConstructor → ref h p.2 (key "constructor") = some p.1))) &&
  [false,true].all fun m => decide (
    ref h (r.generatorFunctionProto m) (key "prototype") = some (r.generatorProto m) ∧
    ref h (r.generatorProto m) (key "constructor") = some (r.generatorFunctionProto m))

theorem links_sound (ok : linksTest r h = true) : prototypeLinks r h opts := by
  simp only [linksTest,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none] at ok
  exact ⟨ok.1.1,fun p hp =>
    ⟨ref_sound (ok.1.2 p hp).1,fun neq _ => ref_sound ((ok.1.2 p hp).2 neq)⟩,
    fun m => let s := ok.2 m (by cases m <;> simp)
             ⟨ref_sound s.1,ref_sound s.2⟩⟩

def globalsTest (r : Realm) (h : Heap) (opts : Options) : Bool :=
  let g := r.globalObject
  let normal := Attributes.data {}
  (h.objects g).any validGlobal &&
  decide (own h g (key "globalThis") = some (normal (.object g)) ∧
    own h g (key "undefined") = some (constant.data .undefined) ∧
    own h g (key "NaN") = some (constant.data (.number .nan)) ∧
    own h g (key "Infinity") = some (constant.data (.number (.inf false)))) &&
  (Intrinsic.functions ++ opts.shared.bindings ++ Intrinsic.others).all (fun i =>
    decide (own h g (.str (i.binding r).1) = some (normal (.object (i.get r))))) &&
  (legacyGlobals r opts).all (fun item =>
    decide (own h g (.str item.1) = some (normal (.object item.2))) &&
    fnTest r h item.2 ⟨item.1,none⟩ 1 r.functionProto false false)

theorem globals_sound (owning : Owned r h ((legacyGlobals r opts).map Prod.snd))
    (env : h.envs r.globalEnv = some (.global (.create r.globalObject r.globalObject)))
    (ok : globalsTest r h opts = true) : globalProperties r h r.globalObject opts := by
  simp only [globalsTest,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨valid,gt,u,n,i⟩,others⟩,lg⟩
  refine ⟨?_,env,gt,u,n,i,others,fun m hm =>
    ⟨(lg m hm).1,fn_sound owning (List.mem_map_of_mem hm) (lg m hm).2⟩⟩
  cases atG : h.objects r.globalObject with
  | none => simp [atG] at valid
  | some c => exact ⟨c,rfl,by simpa [atG] using valid⟩

def legacyTest (r : Realm) (h : Heap) (opts : Options) : Bool :=
  (legacyGlobals r opts).all fun item =>
    test r h item.2 ⟨item.1,none⟩ 1 r.functionProto false false

/-- Each bit records one object identity. The second projection checks
for collisions while building this set, before reaching any client of
the distinctness condition. -/
def identities : List ObjectId → Nat × Bool
  | [] => (0,true)
  | o::xs =>
    let a := identities xs
    ((2^o.id) ||| a.1, !a.1.testBit o.id && a.2)

theorem member (xs : List ObjectId) (o : ObjectId) :
    (identities xs).1.testBit o.id = true ↔ o ∈ xs := by
  induction xs with
  | nil => simp [identities]
  | cons a xs ih =>
    cases o
    cases a
    simp only [identities,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons,ObjectId.mk.injEq]
    rw [eq_comm]

theorem distinct {xs : List ObjectId} (ok : (identities xs).2 = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    apply List.nodup_cons.mpr
    simp only [identities,Bool.and_eq_true_iff,Bool.not_eq_true'] at ok
    exact ⟨fun m => Bool.false_ne_true (ok.1.symm.trans ((member xs a).mpr m)), ih ok.2⟩

def independentTest (r : Realm) (h : Heap) (opts : Options) : Bool :=
  (identities (directFunctions r h opts ++
    (prototypePairs r).filterMap (fun pair => if pair.2 = r.functionProto then none else some pair.2) ++
    (Intrinsic.all.filterMap fun i =>
      if i ∈ Constructors ∨ i ∈ Intrinsic.functions ∨ i = .ThrowTypeError then none
      else some (i.get r)))).2

end Ecma262.Runtime.RealmAudit
