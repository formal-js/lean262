module

public import Ecma262.Runtime.JSONRecords
public import Ecma262.Runtime.JSONStringify

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSON.Replacer
open Records

/-- Forward order as in the specification's [[PropertyList]]. -/
def includeName (names : List JSString) : Option JSString → List JSString
  | none => names
  | some k => if k ∈ names then names else names ++ [k]

theorem include_nodup {names : List JSString} (ok : names.Nodup) (item : Option JSString) :
    (includeName names item).Nodup := by
  cases item with
  | none => exact ok
  | some k =>
    rw [includeName]
    split
    · exact ok
    · rw [List.nodup_append]
      exact ⟨ok,by simp,by rintro _ h _ h' rfl; simp at h'; subst_vars; contradiction⟩

theorem contains (names : List JSString) (item : Option JSString) (k : JSString) :
    k ∈ includeName names item ↔ k ∈ names ∨ item = some k := by
  cases item with
  | none => simp [includeName]
  | some s =>
    rw [includeName]
    split
    · constructor
      · exact Or.inl
      · rintro (mem|eq)
        · exact mem
        · cases eq; assumption
    · simp [eq_comm]

def entry (r : Realm) (o : ObjectId) (i : Nat) : Program (Option JSString) := do
  let k ← indexKey i
  let value ← get o k
  propertyItem r value

/-- Length is taken once. Each Get and its succeeding conversion occur
in the heap left by the previous index, also for duplicates. -/
def traverse (r : Realm) (o : ObjectId) : List Nat → List JSString → Program SerializationRecord
  | [], names => .done {propertyList := some names}
  | i :: is, names => Program.bind (entry r o i) fun item =>
    traverse r o is (includeName names item)

private def loop (r : Realm) (o : ObjectId) (indices : List Nat) (acc : List JSString) :
    Program SerializationRecord := do
  let mut keys := acc
  for i in indices do
    let value ← get o (← indexKey i)
    if let some s ← propertyItem r value then
      unless keys.contains s do keys := s :: keys
  return {propertyList := some keys.reverse}

private theorem loop_eq (r : Realm) (o : ObjectId) (indices : List Nat) (acc : List JSString) :
    loop r o indices acc = traverse r o indices acc.reverse := by
  induction indices generalizing acc with
  | nil => rfl
  | cons i is ih =>
    simp only [loop,List.forIn_cons,traverse,entry,
      show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    apply congrArg (Program.bind (indexKey i))
    funext k
    apply congrArg (Program.bind (get o k))
    funext v
    apply congrArg (Program.bind (propertyItem r v))
    funext item
    cases item with
    | none => exact ih acc
    | some s =>
      dsimp only
      by_cases hit : s ∈ acc
      · rw [includeName,ite_eq_left (List.mem_reverse.mpr hit),ite_eq_left (List.contains_iff_mem.mpr hit)]
        exact ih acc
      · rw [includeName,ite_eq_right (mt List.mem_reverse.mp hit),ite_eq_right (mt List.contains_iff_mem.mp hit)]
        rw [← List.reverse_cons]
        exact ih (s :: acc)

theorem object_eq (r : Realm) (o : ObjectId) :
    replacerRecord r (.object o) = (do
      if ← isCallable (.object o) then return {replacer := some o}
      unless ← isArray (.object o) do return {}
      let len ← lengthOfArrayLike r o
      traverse r o (List.range len) []) := by
  unfold replacerRecord
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,List.range_eq_range']
  apply congrArg (Program.bind (isCallable (.object o)))
  funext callable
  split
  · rfl
  apply congrArg (Program.bind (isArray (.object o)))
  funext array
  split
  · apply congrArg (Program.bind (lengthOfArrayLike r o))
    funext len
    exact loop_eq r o _ []
  · rfl

inductive Scan (δ : Dispatch) (r : Realm) (o : ObjectId) :
    Heap → List Nat → List JSString → Heap → Outcome SerializationRecord → Prop
  | finish : Scan δ r o h [] keys h (.ok {propertyList := some keys})
  | next (key : Runs δ h (indexKey i) h₁ (.ok k))
      (read : Runs δ h₁ (get o k) h₂ (.ok v))
      (convert : Runs δ h₂ (propertyItem r v) h₃ (.ok item))
      (tail : Scan δ r o h₃ is (includeName keys item) h' out) :
      Scan δ r o h (i::is) keys h' out
  | abrupt (step : Runs δ h (entry r o i) h' (.error e)) :
      Scan δ r o h (i::is) keys h' (.error e)

variable {δ : Dispatch} {r : Realm} {h h' : Heap} {o : ObjectId}

theorem scan_iff (indices : List Nat) (names : List JSString) :
    Runs δ h (traverse r o indices names) h' out ↔ Scan δ r o h indices names h' out := by
  induction indices generalizing names h with
  | nil =>
    constructor
    · intro run; cases run; exact .finish
    · intro read; cases read; exact .done
  | cons i is ih =>
    rw [traverse,Conventions.question_iff]
    constructor
    · rintro (⟨mid,it,step,tail⟩ | ⟨e,step,rfl⟩)
      · obtain ⟨_,k,key,rest⟩ := bind_ok.mp step
        obtain ⟨_,v,read,convert⟩ := bind_ok.mp rest
        exact .next key read convert ((ih _).mp tail)
      · exact .abrupt step
    · intro scan
      cases scan with
      | next key read convert tail =>
        exact .inl ⟨_,_,.bind_normal key (.bind_normal read convert),(ih _).mpr tail⟩
      | abrupt step => exact .inr ⟨_,step,rfl⟩

theorem Scan.nodup (scan : Scan δ r o h indices names h' out)
    (ok : names.Nodup) (normal : out = .ok record) :
    ∃ keys, record = {propertyList := some keys} ∧ keys.Nodup := by
  induction scan with
  | finish => cases normal; exact ⟨_,rfl,ok⟩
  | next _ _ _ _ ih => exact ih (include_nodup ok _) normal
  | abrupt => contradiction

/-- All successful array replacers have an ordered list without repeated
names. The Scan witness specifies first occurrence and the full sequence
of Get and ToString effects. -/
theorem array_iff (o : ObjectId) (record : SerializationRecord) :
    Runs δ h (replacerRecord r (.object o)) h' (.ok record) ∧ record.propertyList.isSome ↔
    ∃ h₁ h₂ h₃ n,
      Runs δ h (isCallable (.object o)) h₁ (.ok false) ∧
      Runs δ h₁ (isArray (.object o)) h₂ (.ok true) ∧
      Runs δ h₂ (lengthOfArrayLike r o) h₃ (.ok n) ∧
      Scan δ r o h₃ (List.range n) [] h' (.ok record) := by
  rw [object_eq]
  constructor
  · rintro ⟨run,has⟩
    obtain ⟨h₁,a,callable,rest⟩ := bind_ok.mp run
    cases a with
    | true => cases rest; contradiction
    | false =>
      obtain ⟨h₂,b,array,rest⟩ := bind_ok.mp rest
      cases b with
      | false => cases rest; contradiction
      | true =>
        obtain ⟨h₃,n,length,tail⟩ := bind_ok.mp rest
        exact ⟨_,_,_,_,callable,array,length,(scan_iff _ _).mp tail⟩
  · rintro ⟨_,_,_,_,callable,array,length,scan⟩
    obtain ⟨_,rfl,_⟩ := scan.nodup (by simp) rfl
    exact ⟨.bind_normal callable (.bind_normal array
      (.bind_normal length ((scan_iff _ _).mpr scan))),rfl⟩

end Ecma262.Runtime.JSON.Replacer
