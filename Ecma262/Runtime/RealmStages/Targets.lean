module

public import Ecma262.Runtime.RealmStages.Errors
public import Ecma262.Runtime.StringInstances

@[expose] public section

namespace Ecma262.Runtime.RealmStages

/-- The Array prototype is itself an Array exotic. None of the installed
method names may hit its length or its indexed definition branch. For
the empty String prototype the virtual code unit lookup always misses. -/
def extraTarget (c : Cell) (k : Key) : Bool :=
  c.base.extensible && c.typedArray.isNone && match c.flavor with
  | .array => k != lengthKey && (Ordinary.arrayIndex k).isNone
  | .string s => s == JSString.empty
  | _ => false

theorem extra_data (r : Realm) (h : Heap) (o : ObjectId) (c : Cell) (k : Key) (v : Value)
    (w cfg : Bool) (atTarget : h.objects o = some c) (norm : extraTarget c k)
    (empty : c.base.own k = none) :
    Runs (stageDispatch r) h (installData o k v w cfg)
      (h.set o (data c k v w cfg)) (.ok ()) := by
  unfold extraTarget at norm
  obtain ⟨both,kind⟩ := Bool.and_eq_true_iff.mp norm
  obtain ⟨ext,plain⟩ := Bool.and_eq_true_iff.mp both
  have clean := Option.isNone_iff_eq_none.mp plain
  let d : Descriptor := ⟨.data (some v) (some w),some false,some cfg⟩
  let realm := (h.contexts.head?.map ExecutionContext.realm).getD r
  have define : Runs (stageDispatch r) h (saveChange o c (c.base.defineOwnProperty k d))
      (h.set o (data c k v w cfg)) (.ok true) := by
    simp only [Ordinary.defineOwnProperty,empty,Descriptor.validate,ext,↓reduceIte]
    exact .step (.write atTarget) .done
  cases fk : c.flavor <;> simp [fk] at kind
  case array =>
    refine .step (response := .ok true) (h' := h.set o (data c k v w cfg)) (.invoke atTarget (body := arrayDefine realm o c k d) ?_ ?_) .done
    · simp only [stageDispatch,ecmaDispatch,runtimeDispatch,fk,clean,objectDispatch,
        Option.isSome_none,Bool.false_eq_true,↓reduceIte,arrayBody]
      rfl
    · simp only [arrayDefine,kind.1,kind.2,↓reduceIte]
      exact define
  case string s =>
    have same : s = JSString.empty := Subtype.ext kind
    subst s
    refine .step (response := .ok true) (h' := h.set o (data c k v w cfg)) (.invoke atTarget (body := stringDefine realm o c JSString.empty k d) ?_ ?_) .done
    · simp only [stageDispatch,ecmaDispatch,runtimeDispatch,fk,clean,objectDispatch,
        Option.isSome_none,Bool.false_eq_true,↓reduceIte,stringBody]
      rfl
    · have read := StringInstances.virtual_query realm (stageDispatch r) h JSString.empty k
      have miss : StringInstances.virtualOwn JSString.empty k = none := rfl
      rw [miss] at read
      unfold stringDefine
      rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ by rfl,read.bind_iff]
      exact define

end Ecma262.Runtime.RealmStages
