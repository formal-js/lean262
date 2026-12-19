module

public import Ecma262.Runtime.ArraySearch.Select

@[expose] public section

namespace Ecma262.Runtime.ArraySearch
open ReferenceRecords
open OperatorsAudit (coercion run_coercion followed_assoc)
open NumberAudit (count)
open Flatten (Installed Link publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg x value search : Value}
  {i pos len n : Nat} {k : Key} {z : Extended}
local notation "dispatch" => ecmaDispatch initial opts host policy

open DestructuringAudit (define run_define)
open DestructuringAudit.Fresh (Ready data)
open ArrayInstances (initial)
open Invariants (arrayObject)

structure Row where
  index : Nat
  text : JSString
  value : Value
  before : Heap
  after : Heap

def Row.key (row : Row) := Key.str row.text

/-- Store the actual heaps on each side of the source getter separately
from the target definition. The selected index skips the getter entirely. -/
def history (δ : Dispatch) (o target : ObjectId) (pos : Nat) (value : Value) :
    Heap → List Row → Heap → Prop
  | h, [], f => f = h
  | h, row :: rest, f =>
    row.before = h ∧ (Number.ofInt row.index).ToString decimal row.text ∧
    source δ o pos value row.index row.key h row.after (.ok row.value) ∧
    ∃ z, define δ target row.key row.value row.after z (.ok ()) ∧
      history δ o target pos value z rest f

variable {rows : List Row} {indices : List Nat} {row : Row} {c : Cell}

theorem history_iff :
    copy δ o target pos value indices h final (.ok v) ↔
    v = .object target ∧ ∃ rows, rows.map Row.index = indices ∧
      history δ o target pos value h rows final := by
  constructor
  · intro go
    refine ⟨copy_result go,?_⟩
    induction indices generalizing h with
    | nil => exact ⟨[],rfl,go.1⟩
    | cons i rest ih =>
      rw [copy,followed_ok] at go
      obtain ⟨m,_,made,tail⟩ := go
      obtain ⟨rows,eq,tr⟩ := ih tail
      rw [write,followed_ok] at made
      obtain ⟨u,_,⟨unchanged,s,same,rep⟩,part⟩ := made
      subst u
      cases same
      obtain ⟨z,a,read,wrote⟩ := followed_ok.mp part
      exact ⟨⟨i,s,a,h,z⟩::rows,by simp [eq],rfl,rep,read,_,wrote,tr⟩
  · rintro ⟨rfl,rows,rfl,tr⟩
    induction rows generalizing h with
    | nil => exact ⟨tr,rfl⟩
    | cons row rest ih =>
      obtain ⟨eq,rep,read,z,wrote,tail⟩ := tr
      exact .inl ⟨z,(),.inl ⟨_,row.key,⟨rfl,row.text,rfl,rep⟩,.inl ⟨_,_,read,wrote⟩⟩,ih tail⟩

theorem history_row (trace : history δ o target pos value h rows final) (mem : row ∈ rows) :
    (Number.ofInt row.index).ToString decimal row.text ∧
    (if row.index = pos then row.after = row.before ∧ row.value = value
    else Runs δ row.before (get o row.key) row.after (.ok row.value)) := by
  induction rows generalizing h with
  | nil => contradiction
  | cons first rest ih =>
    obtain ⟨eq,rep,read,_,_,tail⟩ := trace
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨rep,?_⟩
      rw [eq]
      unfold source at read
      split
      · rename_i same
        rw [ite_eq_left same] at read
        exact ⟨read.1,Except.ok.inj read.2⟩
      · rename_i ne
        rw [ite_eq_right ne] at read
        exact Conventions.method_iff.mpr read
    · exact ih tail mem

/-- This condition is local to the *actual* source reads. It allows
mutating the source, changing prototypes, and all unrelated heap effects.
It is tracked explicitly because the semantics admits arbitrary initial
heaps and dispatches that can name even the new target. -/
def Protected (target : ObjectId) (rows : List Row) :=
  ∀ row ∈ rows, row.after.objects target = row.before.objects target

theorem initial_ready (r : Realm) (small : len < 2^32) : Ready (ArrayInstances.initial r len) len := by
  obtain ⟨valid,_,ext,_,length,empty⟩ := ArrayInstances.initial_properties r none small
  refine ⟨valid,ArrayInstances.shape_at valid ⟨small,length⟩,ext,?_⟩
  intro k p diff prop
  rw [empty k diff] at prop
  contradiction

structure Post (c b : Cell) (len : Nat) (rows : List Row) : Prop where
  ready : Ready b len
  parent : b.base.prototype = c.base.prototype
  writes : ∀ row ∈ rows, b.base.own row.key = some (data row.value)
  kept : ∀ k, k ≠ lengthKey → (∀ row ∈ rows, k ≠ row.key) → b.base.own k = c.base.own k

theorem history_post (trace : history δ o target pos value h rows final)
    (arrays : TemplateAudit.Arrays δ) (protectedRows : Protected target rows)
    (found : h.objects target = some c) (ready : Ready c len)
    (inside : ∀ row ∈ rows, row.index < len) (unique : (rows.map Row.index).Nodup) :
    ∃ b, final.objects target = some b ∧ Post c b len rows := by
  induction rows generalizing h c with
  | nil =>
    have same : final = h := trace
    exact ⟨c,by rw [same,found],ready,rfl,by simp,fun _ _ _ => rfl⟩
  | cons row rest ih =>
    obtain ⟨eq,format,_,m,wrote,tail⟩ := trace
    have held : row.after.objects target = some c := (protectedRows row (by simp)).trans
      (by rw [eq,found])
    have lt := inside row (by simp)
    have small := ready.shape.bound
    have index : row.index < 2^32-1 := by omega
    let a := DestructuringAudit.Fresh.install c len row.index row.key row.value
    have changed := ready.install format row.value
    have ok : Ready a len := by
      have rdy := changed.ready
      rw [DestructuringAudit.Fresh.newLength,ite_eq_left index,Nat.max_eq_left lt] at rdy
      exact rdy
    rw [← run_define] at wrote
    have post : m = row.after.set target a :=
      ((ready.definition arrays held format row.value _ _).mp wrote).1
    simp only [List.map_cons,List.nodup_cons] at unique
    obtain ⟨b,atB,done_⟩ := ih tail (fun t mem => protectedRows t (by simp [mem]))
      (show m.objects target = some a by rw [post,Heap.get_set]) ok
      (fun t mem => inside t (by simp [mem])) unique.2
    refine ⟨_,atB,done_.ready,done_.parent.trans changed.proto,?_,?_⟩
    · intro t member
      rcases List.mem_cons.mp member with rfl | later
      · rw [done_.kept t.key (DestructuringAudit.Fresh.not_length format) ?_]
        · exact changed.written
        intro other mem same
        have otherfmt := (history_row tail mem).1
        have idx : Ordinary.arrayIndex t.key = some t.index :=
          (DestructuringAudit.Fresh.array_index format).mpr ⟨rfl,index⟩
        rw [same] at idx
        exact unique.1 (List.mem_map.mpr ⟨other,mem,
          ((DestructuringAudit.Fresh.array_index otherfmt).mp idx).1⟩)
      · exact done_.writes _ later
    · intro k ne other
      exact (done_.kept k ne (fun t mem => other t (by simp [mem]))).trans
        (changed.kept k (other _ (by simp)) ne)

/-- A successful with call always has a fresh target and one row for
every integer in [0,len). A source getter touching the fresh object must
be visible in that same history if any of the concrete descriptor or
density assertions fail. -/
theorem dense (go : replace dispatch r o len value z h final (.ok v)) :
    ∃ (j : Nat) (a : ObjectId) (log : List Row),
      z = .finite j ∧ j < len ∧ len < 2^32 ∧ h.objects a = none ∧ v = .object a ∧
      log.map Row.index = ascending len 0 ∧
      history dispatch o a j value (h.set a (ArrayInstances.initial r len)) log final ∧
      (Protected a log →
        ∃ b, final.objects a = some b ∧ Ready b len ∧ b.base.prototype = some r.arrayProto ∧
          (∀ i, i < len → ∃ row ∈ log, row.index = i ∧ Index.Spelling row.key i ∧
            b.base.own row.key = some (data row.value) ∧
            (if i = j then row.after = row.before ∧ row.value = value
              else Runs dispatch row.before (get o row.key) row.after (.ok row.value))) ∧
          ∀ k, k ≠ lengthKey → (∀ row ∈ log, k ≠ row.key) → b.base.own k = none) := by
  obtain ⟨j,a,select,valid,small,fresh,done_⟩ := replace_ok.mp go
  obtain ⟨result,log,order,trace⟩ := history_iff.mp done_
  refine ⟨j,a,log,select,valid,small,fresh,result,order,trace,?_⟩
  intro frame
  have inside : ∀ row ∈ log, row.index < len := by
    intro t mem
    apply ((forward_member 0).mp _).2
    rw [← order]
    exact List.mem_map_of_mem mem
  have unique : (log.map Row.index).Nodup := by
    rw [order,List.nodup_iff_pairwise_ne]
    exact (forward_order _ _).imp (fun lt => Nat.ne_of_lt lt)
  obtain ⟨b,found,post⟩ := history_post trace (TemplateAudit.ecma initial opts host policy) frame
    (Heap.get_set ..) (initial_ready r small) inside unique
  refine ⟨b,found,post.ready,post.parent,?_,?_⟩
  · intro p lt
    have mem := (forward_member (i := p) 0).mpr ⟨Nat.zero_le _,lt⟩
    rw [← order] at mem
    obtain ⟨t,l,rfl⟩ := List.mem_map.mp mem
    obtain ⟨format,behavior⟩ := history_row trace l
    exact ⟨t,l,rfl,⟨t.text,rfl,Index.ofInt_digits _ (by omega) format⟩,post.writes t l,behavior⟩
  · intro k ne other
    exact (post.kept k ne other).trans
      ((ArrayInstances.initial_properties r none small).2.2.2.2.2 k ne)

theorem copy_error :
    copy δ o target pos value indices h final (.error reason) ↔
      ∃ rows m j rest, indices = rows.map Row.index ++ j :: rest ∧
        history δ o target pos value h rows m ∧
        write δ o target pos value j m final (.error reason) := by
  constructor
  · induction indices generalizing h with
    | nil => rintro ⟨_,eq⟩; contradiction
    | cons i is ih =>
      rw [copy,followed_error]
      rintro (bad | ⟨u,_,ok,tail⟩)
      · exact ⟨[],h,i,is,rfl,rfl,bad⟩
      obtain ⟨log,m,j,rest,rfl,steps,err⟩ := ih tail
      rw [write,followed_ok] at ok
      obtain ⟨z,_,⟨same,s,e,rep⟩,part⟩ := ok
      subst z
      cases e
      obtain ⟨t,a,read,wrote⟩ := followed_ok.mp part
      exact ⟨⟨i,s,a,h,t⟩::log,m,j,rest,rfl,⟨rfl,rep,read,u,wrote,steps⟩,err⟩
  · rintro ⟨log,m,j,rest,rfl,steps,bad⟩
    induction log generalizing h with
    | nil =>
      have eq : m = h := steps
      subst m
      exact .inr ⟨_,bad,rfl⟩
    | cons row rest ih =>
      obtain ⟨_,rep,read,z,wrote,tail⟩ := steps
      exact .inl ⟨z,(),.inl ⟨_,row.key,⟨rfl,row.text,rfl,rep⟩,.inl ⟨_,_,read,wrote⟩⟩,ih tail⟩

/-- Characterize a failing copy at the first unfinished index. The
CreateDataPropertyOrThrow step is infallible if the fresh target was
preserved. Otherwise, record an actual getter that altered that target.
This makes no assumption about which heaps a user callback can name. -/
theorem failure_site {start : Heap}
    (small : len < 2^32)
    (bad : copy dispatch o target pos value (ascending len 0)
      (start.set target (ArrayInstances.initial r len)) final (.error reason)) :
    ∃ rows m j rest s, ascending len 0 = rows.map Row.index ++ j :: rest ∧
      history dispatch o target pos value (start.set target (ArrayInstances.initial r len)) rows m ∧
      (Number.ofInt (j : Nat)).ToString decimal s ∧
      ((j ≠ pos ∧ Runs dispatch m (get o (.str s)) final (.error reason)) ∨
       (∃ row ∈ rows, row.index ≠ pos ∧ row.after.objects target ≠ row.before.objects target) ∨
       ∃ u v, j ≠ pos ∧ Runs dispatch m (get o (.str s)) u (.ok v) ∧
         u.objects target ≠ m.objects target) := by
  obtain ⟨log,m,j,rest,order,trace,failure⟩ := copy_error.mp bad
  rw [write,followed_error] at failure
  rcases failure with ⟨_,_,eq,_⟩|⟨a,_,⟨same,s,eq,format⟩,step⟩
  · contradiction
  subst a
  cases eq
  refine ⟨log,m,j,rest,s,order,trace,format,?_⟩
  rw [followed_error] at step
  rcases step with read|⟨u,v,read,defineFailed⟩
  · unfold source at read
    split at read
    · cases read.2
    · exact .inl ⟨by assumption,Conventions.method_iff.mpr read⟩
  right
  by_cases protectedRows : Protected target log
  · have inside : ∀ t ∈ log, t.index < len := by
      intro t mem
      apply ((forward_member 0).mp _).2
      rw [order]
      exact List.mem_append_left _ (List.mem_map_of_mem mem)
    have unique : (log.map Row.index).Nodup := by
      have orderAll : (ascending len 0).Nodup :=
        List.nodup_iff_pairwise_ne.mpr ((forward_order _ _).imp (fun lt => Nat.ne_of_lt lt))
      rw [order] at orderAll
      exact (List.nodup_append.mp orderAll).1
    obtain ⟨c,atC,post⟩ := history_post trace (TemplateAudit.ecma initial opts host policy)
      protectedRows (Heap.get_set ..) (initial_ready r small) inside unique
    have changed : u.objects target ≠ m.objects target := by
      intro same
      rw [← run_define] at defineFailed
      have exactStep := post.ready.definition (TemplateAudit.ecma initial opts host policy)
        (same.trans atC) format v
      cases ((exactStep _ _).mp defineFailed).2
    unfold source at read
    split at read
    · exact False.elim (changed (congrArg (fun heap : Heap => heap.objects target) read.1))
    · exact .inr ⟨_,_,by assumption,Conventions.method_iff.mpr read,changed⟩
  · left
    apply Classical.byContradiction
    intro no
    apply protectedRows
    intro t mem
    by_cases same : t.index = pos
    · have behavior := (history_row trace mem).2
      rw [ite_eq_left same] at behavior
      rw [behavior.1]
    · exact Classical.byContradiction fun ne => no ⟨t,mem,same,ne⟩

end Ecma262.Runtime.ArraySearch
