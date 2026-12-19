module

public import Ecma262.Runtime.ObjectGrouping.Output

@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping
open ReferenceRecords
open DestructuringAudit.Fresh (data)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h final : Heap} {c : Cell}
    {items cb value : Value} {o : ObjectId} {gs : Groups Key}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

def PointsTo (c : Cell) (k : Key) (arr : ObjectId) : Prop :=
  c.base.own k = some (data (.object arr))

theorem PointsTo.unique (p : PointsTo c k a) (q : PointsTo c k b) : a = b := by
  have eq := p.symm.trans q
  cases eq
  rfl

/-- Only the destination and newly allocated objects change. Each new
key gets a different fresh array and all previous fields survive. -/
structure Written (r : Realm) (h : Heap) (o : ObjectId) (c : Cell)
    (gs : Groups Key) (final : Heap) (d : Cell) : Prop where
  live : final.objects o = some d
  plain : Plain none d
  order : d.base.order = c.base.order ++ keys gs
  preserved : ∀ k, k ∉ keys gs → d.base.own k = c.base.own k
  fields : ∀ k, k ∈ keys gs → ∃ a cell, PointsTo d k a ∧ h.objects a = none ∧
    final.objects a = some cell ∧ ArrayData r (bucket k gs) cell
  separate : ∀ k l a, k ∈ keys gs → l ∈ keys gs → PointsTo d k a → PointsTo d l a → k = l
  frame : ∀ j cell, j ≠ o → h.objects j = some cell → final.objects j = some cell

theorem written (live : h.objects o = some c) (plain : Plain none c)
    (unique : (c.base.order ++ keys gs).Nodup)
    (small : ∀ k, k ∈ keys gs → (bucket k gs).length < 2^53)
    (act : Runs dispatch h (emit r o gs) final out) :
    out = .ok (.object o) ∧ ∃ d, Written r h o c gs final d := by
  induction gs generalizing h c with
  | nil =>
    change Runs _ _ (.done (Value.object o)) _ _ at act
    cases act
    exact ⟨rfl,c,live,plain,(List.append_nil _).symm,fun _ _ => rfl,
      fun _ no => (List.not_mem_nil no).elim,fun _ _ _ no => (List.not_mem_nil no).elim,
      fun _ _ _ ok => ok⟩
  | cons pair rest ih =>
    obtain ⟨k,vs⟩ := pair
    change (c.base.order ++ k::keys rest).Nodup at unique
    have notOld : k ∉ c.base.order :=
      fun mem => (List.nodup_append.mp unique).2.2 k mem k (by simp) rfl
    have first : k ∉ keys rest := (List.nodup_cons.mp (List.nodup_append.mp unique).2.1).1
    have bound : vs.length < 2^53 := by simpa [bucket] using small k (by simp [keys])
    rw [emit_cons,Conventions.steps_iff] at act
    obtain ⟨mid,_,create,restRun⟩ := act
    obtain ⟨a,fresh,rfl,_,⟨b,store,array⟩,others⟩ :=
      (array_iff (TemplateAudit.ecma _ _ _ _) bound).mp create
    have ne : o ≠ a := by rintro rfl; rw [fresh] at live; contradiction
    let added := put c k (.object a)
    let next := mid.set o added
    have defn := plain.define (initial := initial) (opts := opts) (host := host) (policy := policy)
      ((others o ne).trans live) k (.object a)
    obtain ⟨_,_,define,tail⟩ := Conventions.steps_iff.mp restRun
    obtain ⟨rfl,rfl⟩ := (defn _ _).mp define
    have order : added.base.order = c.base.order ++ [k] := by simp [added,put,Ordinary.put,notOld]
    have disjoint : (added.base.order ++ keys rest).Nodup := by
      rw [order,List.append_assoc,List.singleton_append]; exact unique
    have later (j : Key) (mem : j ∈ keys rest) : (bucket j rest).length < 2^53 := by
      have diff : j ≠ k := by rintro rfl; contradiction
      simpa [bucket,diff] using small j (List.mem_cons_of_mem _ mem)
    obtain ⟨res,d,w⟩ := ih (Heap.get_set mid o added) (plain.put_data _ _) disjoint later tail
    have still : next.objects a = some b := (Heap.get_other mid o a added ne.symm).trans store
    have field : PointsTo d k a := by
      unfold PointsTo; rw [w.preserved _ first]; simp [added,put,Ordinary.put]
    have preserve (j : ObjectId) (cell : Cell) (diff : j ≠ o) (present : h.objects j = some cell) :
        next.objects j = some cell := by
      have other : j ≠ a := by rintro rfl; rw [fresh] at present; contradiction
      exact (Heap.get_other _ _ _ _ diff).trans ((others _ other).trans present)
    have apart (j : Key) (mem : j ∈ keys rest) (same : PointsTo d j a) : False := by
      obtain ⟨_,_,pt,none,_⟩ := w.fields _ mem
      cases same.unique pt
      rw [still] at none; contradiction
    refine ⟨res,d,w.live,w.plain,?_,?_,?_,?_,fun j cell diff present =>
      w.frame j cell diff (preserve j cell diff present)⟩
    · rw [w.order,order,List.append_assoc,List.singleton_append]; rfl
    · intro j absent
      change j ∉ k :: keys rest at absent
      simp only [List.mem_cons,not_or] at absent
      obtain ⟨diff,no⟩ := absent
      rw [w.preserved _ no]; simp [added,put,Ordinary.put,diff]
    · intro j mem
      rcases List.mem_cons.mp mem with eq|yes
      · subst j
        exact ⟨a,b,field,fresh,w.frame _ _ ne.symm still,by simpa [bucket]⟩
      · obtain ⟨arr,cell,point,free,found,ok⟩ := w.fields _ yes
        have fresh' : h.objects arr = none := by
          have diff : arr ≠ o := by
            intro eq; subst arr
            have bad := (Heap.get_set mid o added).symm.trans free; cases bad
          cases ex : h.objects arr with
          | none => rfl
          | some x => rw [preserve arr x diff ex] at free; contradiction
        have diff : j ≠ k := by rintro rfl; contradiction
        exact ⟨_,_,point,fresh',found,by simpa [bucket,diff]⟩
    · intro j l arr jm lm p q
      rcases List.mem_cons.mp jm with eq|jmem <;> rcases List.mem_cons.mp lm with eq2|lmem
      · exact eq.trans eq2.symm
      · subst j; cases field.unique p; exact (apart _ lmem q).elim
      · subst l; cases field.unique q; exact (apart _ jmem p).elim
      · exact w.separate _ _ _ jmem lmem p q

/-- The syntax-independent result of any successful installed groupBy.
All observed keys are exactly the target object's domain in creation
order. Symbol and string keys use the same statement. -/
structure Product (r : Realm) (source : Rows) (final : Heap) (obj : ObjectId) (c : Cell) : Prop where
  live : final.objects obj = some c
  plain : Plain none c
  order : c.base.order = order source
  fields : ∀ k, k ∈ ObjectGrouping.order source → ∃ arr cell, PointsTo c k arr ∧
    final.objects arr = some cell ∧ ArrayData r (select k source) cell
  separate : ∀ k l arr, PointsTo c k arr → PointsTo c l arr → k = l

theorem product (act : steps dispatch r items cb h final (.ok value)) :
    ∃ it start finish rows obj cell,
      ArgumentAudit.sync dispatch r items h start (.ok it) ∧
      Classified dispatch r it cb start 0 finish rows ∧ rows.length < 2^53-1 ∧
      value = .object obj ∧ finish.objects obj = none ∧ Product r rows final obj cell := by
  obtain ⟨finish,groups,runGroup,after⟩ := followed_ok.mp act
  obtain ⟨it,start,rows,sync,trace,bound,eq,unique,stable⟩ := grouped runGroup
  obtain ⟨_,obj,⟨_,fresh,rfl,ans⟩,defs⟩ := followed_ok.mp after
  cases ans
  rw [← run_emit] at defs
  have small (k : Key) (_ : k ∈ keys groups) : (bucket k groups).length < 2^53 := by
    rw [stable,select]
    exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) (by omega)
  obtain ⟨res,cell,w⟩ := written (Heap.get_set finish obj _) (Plain.empty none) unique small defs
  cases res
  have orderEq : cell.base.order = order rows := w.order.trans eq
  have member {k arr} (pt : PointsTo cell k arr) : k ∈ keys groups := by
    rw [eq,← orderEq,cell.base.domain,pt]; rfl
  refine ⟨it,start,finish,rows,obj,cell,sync,trace,bound,rfl,fresh,
    w.live,w.plain,orderEq,?_,fun _ _ _ p q => w.separate _ _ _ (member p) (member q) p q⟩
  intro k mem
  obtain ⟨a,b,pt,_,found,ok⟩ := w.fields k (eq.symm ▸ mem)
  rw [stable] at ok
  exact ⟨a,b,pt,found,ok⟩

end Ecma262.Runtime.ObjectGrouping
