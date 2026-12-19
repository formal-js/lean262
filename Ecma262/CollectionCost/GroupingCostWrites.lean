module

public import Ecma262.CollectionCost.GroupingCost

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.GroupingCost
open Collections Grouping Ecma262.Runtime
open CollectionKeys (normal)

variable {δ : Dispatch} {r caller : Realm} {h f : Heap} {rows : Rows}
  {gs : Output} {s : Ordered Value} {c : Cell} {v : Value} {o : ObjectId}

def flush (r : Realm) (o : ObjectId) (gs : Output) : Program Value := do
  for (k,vs) in gs do
    let a ← createArrayFromList r vs
    storeMap o (appendRecord (← mapIndex o) k (.object a))
  return .object o

theorem publication (r : Realm) (gs : Output) :
    publish r gs = Program.bind (construct r.mapConstructor) fun o => flush r o gs := rfl

theorem flush_cons (r : Realm) (o : ObjectId) (k : Value) (vs : List Value) (gs : Output) :
    flush r o ((k,vs)::gs) = Program.bind (createArrayFromList r vs) fun a =>
      Program.bind (mapIndex o) fun tree =>
      Program.bind (storeMap o (appendRecord tree k (.object a))) fun _ => flush r o gs := by
  simp only [flush,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

/-- The charge is incurred exactly when the indexed append is passed to
storeMap. The concrete successor is the input tree of the next write. -/
inductive Writes (δ : Dispatch) (r : Realm) (o : ObjectId) :
    Heap → Ordered Value → Output → Heap → Rows → Nat → Ordered Value → Prop where
  | nil {h : Heap} {s : Ordered Value} : Writes δ r o h s [] h [] 0 s
  | cons {h mid next f : Heap} {gs : Output} {k : Value} {s : Ordered Value}
      (made : Runs δ h (createArrayFromList r vs) mid (.ok a))
      (load : Runs δ mid (mapIndex o) mid (.ok (Storage.store s)))
      (save : Runs δ mid (storeMap o (appendRecord (Storage.store s) k (.object a))) next (.ok ()))
      (later : Writes δ r o next (Grouping.append s k (.object a)).2 gs f pairs n t) :
      Writes δ r o h s ((k,vs)::gs) f ((k,.object a)::pairs)
        ((Grouping.append s k (.object a)).1+n) t

theorem Writes.measured {pairs : Rows} {n : Nat} {t : Ordered Value}
    (steps : Writes δ r o h s gs f pairs n t) :
    writeAll s pairs = (n,t) ∧ pairs.map Prod.fst = gs.map Prod.fst := by
  induction steps with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ ih => simp only [writeAll,ih.1,List.map_cons,ih.2,true_and]

private theorem install {k : Value} {a : ObjectId} {later : Program Value}
    (live : h.objects o = some c) (slot : c.mapStorage = some (Storage.store s)) :
    Runs δ h (Program.bind (mapIndex o) fun tree =>
      Program.bind (storeMap o (appendRecord tree k (.object a))) fun _ => later) f (.ok v) ↔
    Runs δ (h.set o {c with mapStorage := some (Storage.store (Grouping.append s k (.object a)).2)})
      later f (.ok v) := by
  simp only [mapIndex,storeMap,Bind.bind,Program.bind_assoc,CollectionKeys.Methods.read_at live,slot,
    show ∀ x : Storage Value, pure x = (Program.done x : Program (Storage Value)) from fun _ => rfl,
    CollectionKeys.Methods.done_bind,CollectionKeys.Methods.write_at live,erase_write]

theorem charged (arrays : TemplateAudit.Arrays δ) (live : h.objects o = some c)
    (slot : c.mapStorage = some (Storage.store s))
    (short : ∀ k vs, (k,vs) ∈ gs → vs.length < 2^53)
    (run : Runs δ h (flush r o gs) f (.ok v)) :
    ∃ pairs, Writes δ r o h s gs f pairs (writeAll s pairs).1 (writeAll s pairs).2 ∧
      ∃ d, f.objects o = some d ∧ d.mapStorage = some (Storage.store (writeAll s pairs).2) := by
  induction gs generalizing h c s with
  | nil =>
    change Runs δ h (.endWith (.ok (.object o))) f (.ok v) at run
    cases run
    exact ⟨[],.nil,c,live,slot⟩
  | cons kv rest ih =>
    obtain ⟨k,vs⟩ := kv
    rw [flush_cons] at run
    obtain ⟨m,a,made,later⟩ := normal run
    obtain ⟨_,fresh,eq,_,_,others⟩ := (ObjectGrouping.array_iff arrays (short k vs (by simp))).mp made
    cases eq
    have ne : o ≠ a := by rintro rfl; rw [live] at fresh; contradiction
    have present := (others o ne).trans live
    have next := (install present slot).mp later
    let tree := (Grouping.append s k (.object a)).2
    let c' := {c with mapStorage := some (Storage.store tree)}
    obtain ⟨pairs,trace,found⟩ := ih (s := tree)
      (Heap.get_set m o c') rfl (fun j ws mem => short j ws (List.mem_cons_of_mem _ mem)) next
    have read : Runs δ m (mapIndex o) m (.ok (Storage.store s)) := by
      refine .step (.read present) ?_
      simp only [Program.bind,slot]
      exact .done
    exact ⟨(k,.object a)::pairs,.cons made read (.step (.read present) (.step (.write present) .done))
      trace,found⟩

variable {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {fn : ObjectId} {recv : Value} {args : List Value}
local notation "dispatch" => ecmaDispatch caller opts host policy

/-- One charged chain through the actual dispatch body, from the empty
input indexes through exhaustion, intrinsic construction and every
array allocation, mapIndex read and storeMap write. Both sets of counters
are attached to the concrete tree states, before quotient erasure. -/
theorem chain (run : Runs dispatch h (builtinCall r fn .mapGroupBy recv args opts) f (.ok v)) :
    ∃ first it rows last after target o,
      Runs dispatch h (acquire r (argument args 0) (argument args 1)) first (.ok it) ∧
      Prefix dispatch r it (argument args 1) first 0 (start (List Value)) last
        rows (gather rows).1 (gather rows).2 ∧
      Runs dispatch last (it.takeValue r) after (.ok none) ∧
      Runs dispatch after (construct r.mapConstructor) target (.ok o) ∧
      (∀ c, after.objects r.mapConstructor = some c → CollectionInstances.Installed .map r c →
        ∃ sched : Schedule, sched.rows = rows ∧
          Writes dispatch r o target (start Value) (ordered (gather rows).2) f
            sched.pairs (publishAll sched.pairs).1 (publishAll sched.pairs).2 ∧
          (∃ d, f.objects o = some d ∧ d.mapStorage = some (Storage.store (publishAll sched.pairs).2)) ∧
          FreshWrites (start Value) sched.pairs ∧
          sched.comparisons ≤ (3 * rows.length + 2 * sched.size) * Index.ceiling sched.size) := by
  rw [selected] at run
  obtain ⟨after,groups,loop,make⟩ := normal run
  obtain ⟨first,it,rows,beginning,trace,limit,valid,names,values⟩ := grouped loop
  obtain ⟨last,steps,done⟩ := paid trace (start (List Value))
  rw [publication] at make
  obtain ⟨target,o,constructor,flushRun⟩ := normal make
  refine ⟨first,it,rows,last,after,target,o,beginning,steps,done,constructor,?_⟩
  intro cell current installed
  obtain ⟨p,initial⟩ := empty_map current installed constructor
  have stored : (CollectionInstances.Kind.map.cell p []).mapStorage =
      some (Storage.store (start Value)) := congrArg some (Storage.ext (start_view Value).symm)
  have eq := exact_groups valid names values
  have short : ∀ k vs, (k,vs) ∈ groups → vs.length < 2^53 := by
    intro k vs mem
    rw [eq,expected,List.mem_map] at mem
    obtain ⟨j,_,same⟩ := mem
    cases same
    exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) (by omega)
  obtain ⟨pairs,writes,storage⟩ := charged (TemplateAudit.ecma caller opts host policy)
    initial stored short flushRun
  let sched : Schedule := ⟨rows,pairs,writes.measured.2.trans names⟩
  refine ⟨sched,rfl,?_,storage,sched.fresh,sched.bound⟩
  rw [gathered_exact,← eq]
  exact writes

end Ecma262.CollectionCost.GroupingCost
