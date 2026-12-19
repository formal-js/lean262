module

public import Ecma262.Runtime.ObjectGrouping.Last
public import Ecma262.Runtime.ObjectGrouping.Result

@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping
open ReferenceRecords
open WeakConstructors (enter)
open DestructuringAudit.Fresh (data)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h final : Heap} {c : Cell}
    {items cb value recv : Value} {o fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem property_same (k q : Key) :
    (keyValue k).sameValue (keyValue q) = true ↔ k = q := by
  cases k <;> cases q <;> simp [keyValue,Value.sameValue]

theorem mem_order (k : Key) (rows : Rows) :
    k ∈ order rows ↔ ∃ v, (k,v) ∈ rows := by
  suffices aux : ∀ ks : List Key,
      k ∈ rows.foldl (fun ks row => includeKey ks row.1) ks ↔
        k ∈ ks ∨ ∃ v, (k,v) ∈ rows by simpa [order] using aux []
  induction rows with
  | nil => simp
  | cons pair rows ih =>
    obtain ⟨q,v⟩ := pair
    intro ks
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons,Prod.mk.injEq,includeKey]
    by_cases found : q ∈ ks
    · rw [ite_eq_left found]
      grind
    · rw [ite_eq_right found,List.mem_append,List.mem_singleton]
      grind

/-- The returned object of the installed method. The trace starts with
GetIterator after the call frame has been pushed, while the final fields
are stated on the caller's restored heap. -/
theorem public_product (ins : ObjectPublic.Installed r h)
    (act : Runs dispatch h (ObjectPublic.publicCall r (.ctor .groupBy) recv args)
      final (.ok value)) :
    ∃ fn it start finish rows obj cell,
      ObjectPublic.Link r h (.ctor .groupBy) fn ∧
      ArgumentAudit.sync dispatch r (argument args 0) (enter h r fn) start (.ok it) ∧
      Classified dispatch r it (argument args 1) start 0 finish rows ∧
      rows.length < 2^53-1 ∧ value = .object obj ∧ finish.objects obj = none ∧
      Product r rows final obj cell ∧ final.contexts = h.contexts := by
  obtain ⟨fn,link,eq⟩ := public_group (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins recv args
  obtain ⟨last,body,rfl⟩ := (eq _ _).mp act
  obtain ⟨it,start,finish,rows,obj,cell,sync,trace,small,res,free,p⟩ := product body
  exact ⟨fn,it,start,finish,rows,obj,cell,link,sync,trace,small,res,free,
    ⟨p.live,p.plain,p.order,p.fields,p.separate⟩,rfl⟩

end Ecma262.Runtime.ObjectGrouping
