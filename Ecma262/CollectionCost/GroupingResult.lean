module

public import Ecma262.CollectionCost.GroupingOutput
public import Ecma262.Runtime.CollectionInstances
public import Ecma262.Runtime.BufferConstructors.Creation

@[expose] public section

namespace Ecma262.CollectionCost.Grouping
open Collections Ecma262.Runtime
open CollectionKeys (normal Valid)
open CollectionKeys.Grouping (asEntries)
open CollectionInstances (Installed)

variable {r : Realm} {cb items v : Value} {h f : Heap} {rows : Rows} {gs : Output}
    {o : ObjectId} {c : Cell} {caller : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch caller opts host policy

def expected (rows : Rows) : Output :=
  (order rows).map (fun k => (k,select k rows))

theorem exact_groups (valid : Valid (asEntries gs)) (keys : gs.map Prod.fst = order rows)
    (values : ∀ q, (lookup q (asEntries gs)).getD [] = select q rows) :
    gs = expected rows := by
  unfold expected
  rw [← keys,List.map_map]
  refine (List.map_id gs).symm.trans (List.map_congr_left ?_)
  rintro ⟨k,vs⟩ mem
  have live : some (k,vs) ∈ asEntries gs := List.mem_map_of_mem mem
  have stored : lookup k (asEntries gs) = some vs :=
    valid.lookup_iff.mpr (by rw [valid.canonical k (CollectionKeys.mem_keys.mpr ⟨_,live⟩)]; exact live)
  have eq := values k
  rw [stored,Option.getD_some] at eq
  exact congrArg (Prod.mk k) eq

theorem empty_map (live : h.objects r.mapConstructor = some c)
    (ins : Installed .map r c)
    (run : Runs dispatch h (construct r.mapConstructor) f (.ok o)) :
    ∃ p, f.objects o = some (CollectionInstances.Kind.map.cell p []) := by
  let ctx := CollectionInstances.context r r.mapConstructor
  let action := CollectionInstances.Kind.map.create r (some r.mapConstructor) .undefined
  have body : (dispatch).body h.contexts r.mapConstructor c
      (.construct [] r.mapConstructor) = some (withContext ctx (exposeThrow r action)) := by
    simp only [ecmaDispatch,runtimeDispatch,ins.code,builtinBody,ins.realm,ins.enabled,ite_true]
    rfl
  obtain ⟨_,entered,rfl⟩ := GlobalAudit.restored.mp ((StringInstances.invoke_iff live body).mp run)
  obtain ⟨before,p,_,_,rfl⟩ := (CollectionInstances.empty_iff (k := .map) (.inl rfl)).mp
    (BufferConstructors.exposed_ok.mp entered)
  exact ⟨p,Heap.get_set before o _⟩

/-- A successful invocation exposes the exact trace across iterator and
callback effects. The sole installation condition is checked in the heap
*after* all callbacks, on the intrinsic constructor, not any global binding. -/
theorem result (run : Runs dispatch h (indexed r items cb) f (.ok v)) :
    ∃ start it rows after target o,
      Runs dispatch h (acquire r items cb) start (.ok it) ∧
      Trace dispatch r it cb start 0 after rows ∧
      Runs dispatch after (construct r.mapConstructor) target (.ok o) ∧
      v = .object o ∧
      (∀ c, after.objects r.mapConstructor = some c → Installed .map r c →
        ∃ d xs, f.objects o = some d ∧ d.mapData = some xs ∧
          CollectionKeys.keys xs = order rows ∧ Placed r f (expected rows) xs ∧
          ∀ k arr, some (k,.object arr) ∈ xs → target.objects arr = none) := by
  obtain ⟨after,groups,loop,make⟩ := normal run
  obtain ⟨start,it,rows,beginning,trace,limit,valid,keys,values⟩ := grouped loop
  have eq := exact_groups valid keys values
  rw [publish_eq] at make
  change Runs dispatch after (Program.bind (construct r.mapConstructor) fun x =>
    emit r x groups) f (.ok v) at make
  obtain ⟨target,o,constructor,writes⟩ := normal make
  have returned : v = .object o := by
    clear eq loop valid keys values make constructor
    induction groups generalizing target with
    | nil => cases writes; rfl
    | cons kv gs ih =>
      obtain ⟨k,vs⟩ := kv
      rw [emit_cons] at writes
      obtain ⟨_,_,_,rest⟩ := normal writes
      obtain ⟨_,_,_,rest⟩ := normal rest
      obtain ⟨_,_,_,tail⟩ := normal rest
      exact ih _ tail
  refine ⟨start,it,rows,after,target,o,beginning,trace,constructor,returned,?_⟩
  intro d live ins
  obtain ⟨p,initial⟩ := empty_map live ins constructor
  have bounds : ∀ k vs, (k,vs) ∈ groups → vs.length < 2^53 := by
    intro k vs mem
    rw [eq,expected,List.mem_map] at mem
    obtain ⟨j,_,same⟩ := mem
    cases same
    exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) (by omega)
  obtain ⟨_,_,xs,d',found,slot,placed,fresh⟩ := emit_result (TemplateAudit.ecma caller opts host policy) initial
    (xs := []) rfl bounds writes
  exact ⟨d',xs,found,slot,placed.keys.trans keys,eq ▸ placed,fresh⟩

end Ecma262.CollectionCost.Grouping
