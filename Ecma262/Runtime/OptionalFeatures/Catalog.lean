module

public import Ecma262.Runtime.OptionalFeatures.Choice
public import Ecma262.Runtime.StandardObjects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OptionalFeatures
open Conformance StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The observations use both actual checkpoints. Global functions
exist before SetDefaultGlobalBindings and have the same identities
after it. Aliases are links to the *same* object, not new functions. -/
def Global (r : Realm) (before core final : Heap) (name : JSString) (op : GlobalFunction) :=
  let fn := r.globalFunction op
  before.objects fn = none ∧
  FunctionAt r core fn ⟨name,none⟩ 1 r.functionProto false false ∧
  own final r.globalObject (.str name) = some (Attributes.data {} (.object fn)) ∧
  FunctionAt r final fn ⟨name,none⟩ 1 r.functionProto false false

def Alias (core : Heap) (owner : ObjectId) (also main : Key) :=
  ∃ fn, pointsTo core owner also fn ∧ pointsTo core owner main fn

def Offers (r : Realm) (before core final : Heap) : Feature → Prop
  | .proto => accessor r core ⟨r.objectProto,key "__proto__",lit "__proto__",true⟩
  | .accessors => ∀ n a op, (n,a,op) ∈ legacyMethods → method r core r.objectProto (.str n) n a
  | .weak => pointsTo core (r.weakProto .ref) (key "constructor") (r.weakConstructor .ref)
  | .escape => Global r before core final (lit "escape") .escape
  | .unescape => Global r before core final (lit "unescape") .unescape
  | .string op => method r core r.stringProto (.str op.name) op.name op.arity
  | .trimLeft => Alias core r.stringProto (key "trimLeft") (key "trimStart")
  | .trimRight => Alias core r.stringProto (key "trimRight") (key "trimEnd")
  | .getYear => method r core r.dateProto (key "getYear") (lit "getYear") 0
  | .setYear => method r core r.dateProto (key "setYear") (lit "setYear") 1
  | .toGMTString => Alias core r.dateProto (key "toGMTString") (key "toUTCString")
  | .compile => method r core r.regExpProto (key "compile") (lit "compile") 2

private theorem additional {r : Realm} {core : Heap} {opts : StandardObjects.Options}
    (ok : functionProperties r core opts) (row : ObjectId × Methods)
    (member : row ∈ additionalMethods r opts)
    {n : JSString} {a : Nat} (listed : (n,params a) ∈ row.2) (unique : n ≠ lit "keys") :
    method r core row.1 (.str n) n a := by
  have spec := ok.1 row (List.mem_append_right _ member) _ listed
  simp only [methodName,unique,and_false,ite_false] at spec
  exact spec

variable {p : Profile} {before core final : Heap} {thisValue : ObjectId}

def settings (p : Profile) := options p.hooks p.proto p.accessors p.oldDate

/-- The profile selects actual method headings and alias identities
from the independently checked initial object graph. -/
theorem catalog (post : InitialState p.realm before core final thisValue (settings p))
    (f : Feature) (on : enabled p f = true) : Offers p.realm before core final f := by
  cases f with
  | proto =>
    apply post.methods.2.2.1
    apply List.mem_append_right
    rw [ite_eq_left (show (p.realm.browser || (settings p).protoAccessor) = true from on)]
    exact .head _
  | accessors =>
    intro n a op mem
    apply additional post.methods _ (List.Mem.head _)
    · dsimp only
      rw [ite_eq_left (show (p.realm.browser || (settings p).getterSetters) = true from on)]
      simp only [legacyMethods,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
    · simp only [legacyMethods,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  | weak =>
    have here : (p.realm.weakConstructor .ref,p.realm.weakProto .ref) ∈ prototypePairs p.realm := by
      apply List.mem_append_left
      exact List.mem_append_right _ (List.mem_map.mpr ⟨.ref,by decide,rfl⟩)
    apply (post.prototypes.2.1 _ here).2 _ (.inr (Bool.or_eq_true _ _ |>.mp on))
    intro eq
    have bad := post.intrinsicIds.1 .WeakRef .Iterator eq
    contradiction
  | escape | unescape =>
    have inheritGlobal (n : JSString) (op : GlobalFunction)
        (mem : (n,p.realm.globalFunction op) ∈ legacyGlobals p.realm (settings p)) :
        Global p.realm before core final n op := by
      obtain ⟨fresh,fn⟩ := post.legacyFresh _ mem
      exact ⟨fresh,fn,post.globalBindings.2.2.2.2.2.2.2 _ mem⟩
    apply inheritGlobal
    first | apply List.mem_append_left; rw [ite_eq_left
              (show (p.realm.browser || (settings p).legacy.escape) = true from on)]
          | apply List.mem_append_right; rw [ite_eq_left
              (show (p.realm.browser || (settings p).legacy.unescape) = true from on)]
    exact .head _
  | string op =>
    apply additional post.methods _ (List.Mem.tail _ (.head _))
    · apply List.mem_flatMap.mpr
      refine ⟨op,op.listed,?_⟩
      dsimp only
      rw [ite_eq_left (show (p.realm.browser || (settings p).legacy.strings op) = true from on)]
      exact .head _
    · cases op <;> decide
  | compile =>
    apply additional post.methods _ (List.Mem.tail _ (.tail _ (.head _)))
    · dsimp only
      rw [ite_eq_left (show (p.realm.browser || (settings p).legacy.compile) = true from on)]
      exact .head _
    · decide
  | getYear | setYear =>
    apply additional post.methods _ (List.Mem.tail _ (.tail _ (.tail _ (.head _))))
    · dsimp only
      first | apply List.mem_append_left; rw [ite_eq_left
                (show (p.realm.browser || ((settings p).date || (settings p).legacy.getYear)) = true from on)]
            | apply List.mem_append_right; rw [ite_eq_left
                (show (p.realm.browser || ((settings p).date || (settings p).legacy.setYear)) = true from on)]
      exact .head _
    · decide
  | trimLeft =>
    apply post.methods.2.2.2.1 (p.realm.stringProto,key "trimLeft",p.realm.stringProto,key "trimStart")
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    rw [ite_eq_left (show (p.realm.browser || (settings p).legacy.trimLeft) = true from on)]
    exact .head _
  | trimRight =>
    apply post.methods.2.2.2.1 (p.realm.stringProto,key "trimRight",p.realm.stringProto,key "trimEnd")
    apply List.mem_append_left
    apply List.mem_append_right
    rw [ite_eq_left (show (p.realm.browser || (settings p).legacy.trimRight) = true from on)]
    exact .head _
  | toGMTString =>
    apply post.methods.2.2.2.1 (p.realm.dateProto,key "toGMTString",p.realm.dateProto,key "toUTCString")
    apply List.mem_append_right
    rw [ite_eq_left (show (p.realm.browser || (settings p).date || (settings p).legacy.toGMTString) =
      true from by rw [Bool.or_assoc]; exact on)]
    exact .head _

end Ecma262.Runtime.OptionalFeatures
