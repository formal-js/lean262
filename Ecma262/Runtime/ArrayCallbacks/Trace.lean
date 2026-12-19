module

public import Ecma262.Runtime.ArrayCallbacks.Public

@[expose] public section

namespace Ecma262.Runtime.ArrayCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv cb thisArg v answer : Value} {i n len next : Nat}

variable {a : Visit} {rep : Report} {log : List Report} {k : Key}

def Report.key : Report → Key
  | .hole k | .hit k .. => k

theorem hole : probe δ a i h final (.ok (.hole k)) ↔
    Index.Spelling k i ∧ Runs δ h (hasProperty a.obj k) final (.ok false) := by
  simp only [probe,followed_ok,name]
  constructor
  · rintro ⟨_,key,⟨rfl,_,eq,spell⟩,mid,b,has,rest⟩
    cases eq
    cases b
    · obtain ⟨rfl,eq⟩ := rest
      cases eq
      exact ⟨spell,has⟩
    · simp [followed_ok,success] at rest
  · rintro ⟨spell,has⟩
    exact ⟨_,k,⟨rfl,_,rfl,spell⟩,_,false,has,rfl,rfl⟩

theorem hit : probe δ a i h final (.ok (.hit k v answer)) ↔
    Index.Spelling k i ∧ ∃ first second,
      Runs δ h (hasProperty a.obj k) first (.ok true) ∧
      Runs δ first (get a.obj k) second (.ok v) ∧
      Runs δ second (call a.callback a.thisArg [v,.number (.ofInt i),.object a.obj])
        final (.ok answer) := by
  simp only [probe,followed_ok,name]
  constructor
  · rintro ⟨_,key,⟨rfl,_,eq,spell⟩,mid,b,has,rest⟩
    cases eq
    cases b
    · cases rest.2
    · simp only [ite_true,followed_ok] at rest
      obtain ⟨_,_,get,_,_,call,rfl,eq⟩ := rest
      cases eq
      exact ⟨spell,_,_,has,get,call⟩
  · rintro ⟨spell,_,_,has,get,call⟩
    exact ⟨_,k,⟨rfl,_,rfl,spell⟩,_,true,has,.inl ⟨_,_,get,.inl ⟨_,_,call,rfl,rfl⟩⟩⟩

theorem probe_error : probe δ a i h final (.error e) ↔
    ∃ k, Index.Spelling k i ∧
      (Runs δ h (hasProperty a.obj k) final (.error e) ∨
      ∃ first, Runs δ h (hasProperty a.obj k) first (.ok true) ∧
        (Runs δ first (get a.obj k) final (.error e) ∨
        ∃ second v, Runs δ first (get a.obj k) second (.ok v) ∧
          Runs δ second (call a.callback a.thisArg [v,.number (.ofInt i),.object a.obj])
            final (.error e))) := by
  simp only [probe,followed_error,name,run]
  constructor
  · rintro (⟨_,_,eq,_⟩|⟨_,key,⟨rfl,_,eq,spell⟩,rest⟩)
    · contradiction
    cases eq
    refine ⟨key,spell,?_⟩
    rcases rest with has|⟨first,b,has,bad⟩
    · exact .inl has
    cases b
    · cases bad.2
    · simp [followed_error,success] at bad
      exact .inr ⟨_,has,bad⟩
  · rintro ⟨key,spell,rest⟩
    refine .inr ⟨_,key,⟨rfl,_,rfl,spell⟩,?_⟩
    rcases rest with has|⟨_,has,bad⟩
    · exact .inl has
    · refine .inr ⟨_,true,has,?_⟩
      simpa [followed_error,success,run] using bad

/-- A prefix of *completed, nondecisive* visits. The next probe starts at
exactly the heap left by the preceding write. No condition of freshness,
disjointness or purity is imposed on any operand. -/
inductive Prefix (δ : Dispatch) (a : Visit) :
    Nat → Nat → Heap → List Report → Heap → Prop
  | nil {i next : Nat} {h : Heap} : Prefix δ a i next h [] h
  | cons {i : Nat} {h m : Heap} {rep : Report} {next : Nat} {z : Heap} {rest : List Report} {last : Heap}
      (seen : probe δ a i h m (.ok rep))
      (stored : write δ a next rep m z (.ok ())) (more : stop a rep = none)
      (tail : Prefix δ a (i+1) (next + (selected a rep).toNat) z rest last) :
      Prefix δ a i next h (rep :: rest) last

/-- Exactly the number of dense writes made so far. -/
def count (a : Visit) (log : List Report) := (log.filter (selected a)).length

theorem count_cons : count a (rep :: log) = (selected a rep).toNat + count a log := by
  cases t : selected a rep <;> simp [count,t,Nat.add_comm]

/-- Distinguish exhaustion, decisive answer, failed probe (Has/Get/Call)
and failed output definition. The only successful final step not stored
in the prefix is the first decisive quantifier answer. -/
inductive Exit (δ : Dispatch) (a : Visit) :
    Nat → Nat → Nat → Heap → Heap → Outcome Value → Prop
  | exhausted {i next : Nat} {h : Heap} : Exit δ a i 0 next h h (.ok a.mode.finish)
  | decisive {i next n : Nat} {rep : Report} {h : Heap} (seen : probe δ a i h m (.ok rep))
      (stored : write δ a next rep m z (.ok ())) (last : stop a rep = some b) :
      Exit δ a i (n+1) next h z (.ok (.boolean b))
  | read {i next n : Nat} {h : Heap} (bad : probe δ a i h z (.error e)) : Exit δ a i (n+1) next h z (.error e)
  | define {i next n : Nat} {rep : Report} {h : Heap} (seen : probe δ a i h m (.ok rep))
      (bad : write δ a next rep m z (.error e)) : Exit δ a i (n+1) next h z (.error e)

theorem Exit.run (last : Exit δ a i n next h final out) :
    scan δ a i n next h final out := by
  cases last with
  | exhausted => rw [scan]; exact ⟨rfl,rfl⟩
  | decisive seen stored last =>
    rw [scan]
    refine .inl ⟨_,_,seen,.inl ⟨_,_,stored,?_⟩⟩
    rw [last]
    exact ⟨rfl,rfl⟩
  | read bad => rw [scan]; exact .inr ⟨_,bad,rfl⟩
  | define seen bad => rw [scan]; exact .inl ⟨_,_,seen,.inr ⟨_,bad,rfl⟩⟩

theorem Prefix.run (steps : Prefix δ a i next h log mid)
    (rest : scan δ a (i+log.length) n (next+count a log) mid final out) :
    scan δ a i (log.length+n) next h final out := by
  induction steps with
  | nil => simpa [count] using rest
  | @cons i h m rep next z xs _ seen stored more _ ih =>
    rw [List.length_cons,Nat.succ_add,scan]
    refine .inl ⟨_,_,seen,.inl ⟨_,_,stored,?_⟩⟩
    rw [more]
    apply ih
    simpa only [List.length_cons,count_cons,Nat.add_assoc,Nat.add_comm 1] using rest

theorem scan_iff : scan δ a i len next h final out ↔
    ∃ log mid, log.length ≤ len ∧ Prefix δ a i next h log mid ∧
      Exit δ a (i+log.length) (len-log.length) (next+count a log) mid final out := by
  constructor
  · induction len generalizing i next h with
    | zero =>
      rw [scan]
      rintro ⟨rfl,rfl⟩
      exact ⟨[],_,Nat.le_refl _,.nil,.exhausted⟩
    | succ n ih =>
      rw [scan]
      rintro (⟨m,rep,seen,⟨z,_,stored,rest⟩|⟨_,bad,rfl⟩⟩|⟨_,bad,rfl⟩)
      · cases last : stop a rep with
        | some b =>
          rw [last] at rest
          obtain ⟨rfl,rfl⟩ := rest
          exact ⟨[],_,Nat.zero_le _,.nil,.decisive seen stored last⟩
        | none =>
          rw [last] at rest
          have more := last
          obtain ⟨xs,mid,size,tail,last⟩ := ih rest
          refine ⟨rep :: xs,mid,Nat.succ_le_succ size,.cons seen stored more tail,?_⟩
          simpa only [List.length_cons,count_cons,Nat.succ_sub_succ_eq_sub,Nat.add_assoc,
            Nat.add_comm 1] using last
      · exact ⟨[],_,Nat.zero_le _,.nil,.define seen bad⟩
      · exact ⟨[],_,Nat.zero_le _,.nil,.read bad⟩
  · rintro ⟨log,mid,size,trail,last⟩
    simpa only [Nat.add_sub_of_le size] using trail.run last.run

end Ecma262.Runtime.ArrayCallbacks
