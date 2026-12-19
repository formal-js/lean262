module

public import Ecma262.Runtime.ObjectLists.Public

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLists
open ReferenceRecords
open Collections (IterKind)
set_option maxRecDepth 8192
set_option maxHeartbeats 770000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {src dst : ObjectId} {kind : IterKind}
    {v : Value} {k : Key} {e : Abrupt} {vs : List Value}

theorem strict_error :
    strictSet δ dst k v h f (.error e) ↔
      method δ dst (.set k v (.object dst)) h f (.error e) ∨
        method δ dst (.set k v (.object dst)) h f (.ok false) ∧ e = .fault .typeError := by
  rw [strictSet,followed_error]
  simp [success,ReferenceRecords.failure,Bool.exists_bool]
  grind

private theorem exists_unit {p : Unit → Prop} : (∃ u, p u) ↔ p () :=
  ⟨fun ⟨_,ok⟩ => ok,fun ok => ⟨(),ok⟩⟩

def failedCopyKey (δ : Dispatch) (src dst : ObjectId) (k : Key) (h f : Heap) (e : Abrupt) :=
  method δ src (.own k) h f (.error e) ∨
  ∃ mid d, method δ src (.own k) h mid (.ok (some d)) ∧ d.enumerable = true ∧
    (method δ src (.get k (.object src)) mid f (.error e) ∨
    ∃ after v, method δ src (.get k (.object src)) mid after (.ok v) ∧
      (method δ dst (.set k v (.object dst)) after f (.error e) ∨
       method δ dst (.set k v (.object dst)) after f (.ok false) ∧ e = .fault .typeError))

theorem copy_key_error (u : Unit) :
    copying δ src [] (strictSet δ dst) k u h f (.error e) ↔ failedCopyKey δ src dst k h f e := by
  simp only [copying,List.not_mem_nil,ite_false,failedCopyKey,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨mid,_|d,seen,fail⟩
    · cases fail.2
    cases enum : d.enumerable
    · simp [enum,success] at fail
    · simp only [Option.any_some,enum,ite_true,followed_error,strict_error] at fail
      exact ⟨mid,d,seen,enum,fail⟩
  · rintro ⟨mid,d,seen,enum,fail⟩
    refine ⟨mid,some d,seen,?_⟩
    simpa only [Option.any_some,enum,ite_true,followed_error,strict_error] using fail

/-- All abrupt cases in one source. Boxing a non-nullish primitive
can allocate, but cannot itself yield an abrupt completion. -/
def failedSource (δ : Dispatch) (r : Realm) (dst : ObjectId) (v : Value)
    (h f : Heap) (e : Abrupt) :=
  v ≠ .null ∧ v ≠ .undefined ∧
  ∃ boxed src, objectFor r v h boxed (.ok src) ∧
    (method δ src .ownKeys boxed f (.error e) ∨
    ∃ snapshot keys, method δ src .ownKeys boxed snapshot (.ok keys) ∧
      ∃ pre k suffix mid, keys = pre ++ k :: suffix ∧
        walk (copying δ src [] (strictSet δ dst)) pre () snapshot mid (.ok ()) ∧
        failedCopyKey δ src dst k mid f e)

theorem source_error (u : Unit) :
    source δ r dst v u h f (.error e) ↔ failedSource δ r dst v h f e := by
  unfold source copy failedSource
  split
  · rename_i nullish
    rcases nullish with rfl|rfl <;> simp [success]
  next ok =>
    have no : ¬objectFor r v h f (.error e) := by
      cases v <;> simp [objectFor,wrapper,allocate,success] at ok ⊢
    simp only [followed_error,no,false_or,interrupted,copy_key_error,exists_unit,
      (not_or.mp ok).1,(not_or.mp ok).2,ne_eq,not_false_eq_true,true_and]

theorem assign_error {sources : List Value} :
    assign δ r v sources h f (.error e) ↔
      objectFor r v h f (.error e) ∨
      ∃ boxed dst, objectFor r v h boxed (.ok dst) ∧
        ∃ pre value suffix mid, sources = pre ++ value :: suffix ∧
          walk (source δ r dst) pre () boxed mid (.ok ()) ∧
          failedSource δ r dst value mid f e := by
  simp only [assign,followed_error,interrupted,source_error,exists_unit]
  simp [success]

def failedVisit (δ : Dispatch) (src : ObjectId) (kind : IterKind) (k : Key)
    (h f : Heap) (e : Abrupt) : Prop :=
  match k with
  | .sym _ => False
  | .str _ => method δ src (.own k) h f (.error e) ∨
    ∃ mid d, method δ src (.own k) h mid (.ok (some d)) ∧ d.enumerable = true ∧
      kind ≠ .key ∧ method δ src (.get k (.object src)) mid f (.error e)

theorem visit_error :
    collect δ r src kind k vs h f (.error e) ↔ failedVisit δ src kind k h f e := by
  cases k with
  | sym => simp [collect,failedVisit,success]
  | str name =>
    simp only [collect,failedVisit,followed_error]
    apply or_congr_right
    constructor
    · rintro ⟨mid,_|d,seen,fail⟩
      · cases fail.2
      cases enum : d.enumerable
      · simp [enum,success] at fail
      · refine ⟨mid,d,seen,enum,?_⟩
        cases kind <;> simp [enum,followed_error,success,ArrayIteration.pair] at fail ⊢ <;>
          exact fail
    · rintro ⟨mid,d,seen,enum,kind',bad⟩
      refine ⟨mid,some d,seen,?_⟩
      cases kind <;> simp [enum,followed_error,bad] at kind' ⊢

theorem enumerate_error :
    enumerate δ r v kind h f (.error e) ↔
      objectFor r v h f (.error e) ∨
      ∃ boxed o, objectFor r v h boxed (.ok o) ∧
        (method δ o .ownKeys boxed f (.error e) ∨
        ∃ snapshot keys, method δ o .ownKeys boxed snapshot (.ok keys) ∧
          ∃ pre k suffix mid earlier, keys = pre ++ k :: suffix ∧
            walk (collect δ r o kind) pre [] snapshot mid (.ok earlier) ∧
            failedVisit δ o kind k mid f e) := by
  simp only [enumerate,entries,materialize,followed_error,interrupted,visit_error]
  simp [array,success]

theorem list_error {symbols : Bool} :
    listKeys δ r v symbols h f (.error e) ↔
      objectFor r v h f (.error e) ∨
      ∃ boxed o, objectFor r v h boxed (.ok o) ∧ method δ o .ownKeys boxed f (.error e) := by
  simp [listKeys,own,materialize,followed_error,success,array]

end Ecma262.Runtime.ObjectLists
