module

public import Ecma262.Runtime.ArrayCallbacks.Trace

@[expose] public section

namespace Ecma262.Runtime.ArrayCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv cb thisArg v answer : Value} {i n len next : Nat}

variable {a : Visit} {rep : Report} {log before after : List Report} {k : Key} {all : Bool}

theorem decisive_iff : stop a rep = some b ↔
    ∃ k v answer, rep = .hit k v answer ∧ a.mode = .test (!b) ∧
      answer.toBoolean a.realm.options.web = b := by
  cases rep with
  | hole => simp [stop]
  | hit k v answer =>
    cases m : a.mode with
    | test all =>
      cases all <;> cases b <;> cases t : answer.toBoolean a.realm.options.web <;> simp [stop,m,t,and_assoc]
    | _ => simp [stop,m]

theorem defined (map : a.mode = .map t) :
    write δ a next (.hit k v answer) h final out ↔
      Runs δ h (createDataPropertyOrThrow t k answer) final out := by
  simp only [write,map,run]

theorem compacted (filter : a.mode = .filter t) (yes : answer.toBoolean a.realm.options.web = true) :
    write δ a next (.hit k v answer) h final out ↔
      ∃ dest, Index.Spelling dest next ∧
        Runs δ h (createDataPropertyOrThrow t dest v) final out := by
  simp only [write,filter,yes,ite_true,followed,name,run]
  constructor
  · rintro (⟨_,_,⟨rfl,_,eq,spell⟩,store⟩|⟨_,⟨_,_,bad,_⟩,_⟩)
    · cases eq; exact ⟨_,spell,store⟩
    · contradiction
  · rintro ⟨dest,spell,store⟩
    exact .inl ⟨_,dest,⟨rfl,_,rfl,spell⟩,store⟩

theorem discarded (filter : a.mode = .filter t)
    (no : answer.toBoolean a.realm.options.web = false) :
    write δ a next (.hit k v answer) = success () := by simp [write,filter,no]

theorem Prefix.atIndex (trail : Prefix δ a i next h (before ++ rep :: after) final) :
    ∃ start m z, Prefix δ a i next h before start ∧
      probe δ a (i+before.length) start m (.ok rep) ∧
      write δ a (next+count a before) rep m z (.ok ()) ∧
      stop a rep = none ∧
      Prefix δ a (i+before.length+1) (next+count a before+(selected a rep).toNat) z after final := by
  induction before generalizing h i next with
  | nil =>
    cases trail with
    | cons seen stored more tail => exact ⟨_,_,_,.nil,seen,stored,more,tail⟩
  | cons x xs ih =>
    cases trail with
    | cons seen stored more tail =>
      obtain ⟨start,m,z,past,atK,store,no,last⟩ := ih tail
      refine ⟨start,m,z,.cons seen stored more past,?_⟩
      simpa only [List.length_cons,count_cons,Nat.add_assoc,Nat.add_comm 1]
        using And.intro atK (And.intro store (And.intro no last))

theorem Prefix.atHit (trail : Prefix δ a i next h (before ++ .hit k v answer :: after) final) :
    Index.Spelling k (i+before.length) ∧
      ∃ start first second m z, Prefix δ a i next h before start ∧
        Runs δ start (hasProperty a.obj k) first (.ok true) ∧
        Runs δ first (get a.obj k) second (.ok v) ∧
        Runs δ second (call a.callback a.thisArg [v,.number (.ofInt (i+before.length)),.object a.obj])
          m (.ok answer) ∧
        write δ a (next+count a before) (.hit k v answer) m z (.ok ()) ∧
        stop a (.hit k v answer) = none := by
  obtain ⟨start,m,z,prev,seen,store,no,_⟩ := trail.atIndex
  obtain ⟨spell,first,second,has,get,call⟩ := hit.mp seen
  exact ⟨spell,start,first,second,m,z,prev,has,get,call,store,no⟩

theorem Prefix.atHole (trail : Prefix δ a i next h (before ++ .hole k :: after) final) :
    Index.Spelling k (i+before.length) ∧
      ∃ start m, Prefix δ a i next h before start ∧
        Runs δ start (hasProperty a.obj k) m (.ok false) ∧
        Prefix δ a (i+before.length+1) (next+count a before) m after final := by
  obtain ⟨start,m,z,prev,seen,store,_,later⟩ := trail.atIndex
  obtain ⟨spell,has⟩ := hole.mp seen
  have eq : z = m := store.1
  subst z
  exact ⟨spell,_,_,prev,has,later⟩

theorem Prefix.quantified (trail : Prefix δ a i next h log final) (mode : a.mode = .test all)
    (member : Report.hit k v answer ∈ log) : answer.toBoolean a.realm.options.web = all := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem member
  obtain ⟨_,_,_,_,_,_,more,_⟩ := trail.atIndex
  cases all <;> cases ans : answer.toBoolean a.realm.options.web <;>
    simp [stop,mode,ans] at more ⊢

theorem Prefix.dense (trail : Prefix δ a i 0 h (before ++ .hit k v answer :: after) final)
    (mode : a.mode = .filter t) (yes : answer.toBoolean a.realm.options.web = true) :
    ∃ start first second m z dest, Prefix δ a i 0 h before start ∧
      Runs δ start (hasProperty a.obj k) first (.ok true) ∧
      Runs δ first (get a.obj k) second (.ok v) ∧
      Runs δ second (call a.callback a.thisArg [v,.number (.ofInt (i+before.length)),.object a.obj])
        m (.ok answer) ∧
      Index.Spelling dest (count a before) ∧
      Runs δ m (createDataPropertyOrThrow t dest v) z (.ok ()) := by
  obtain ⟨_,start,first,second,m,z,prev,has,get,call,store,_⟩ := trail.atHit
  obtain ⟨dest,spell,write⟩ := (compacted mode yes).mp store
  exact ⟨_,_,_,_,_,_,prev,has,get,call,by simpa using spell,write⟩

theorem scan_error : scan δ a 0 len 0 h final (.error e) ↔
    ∃ log m, log.length < len ∧ Prefix δ a 0 0 h log m ∧
      (probe δ a log.length m final (.error e) ∨
       ∃ z rep, probe δ a log.length m z (.ok rep) ∧
          write δ a (count a log) rep z final (.error e)) := by
  rw [scan_iff]
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨log,m,bound,steps,last⟩
    cases rem : len - log.length with
    | zero => rw [rem] at last; cases last
    | succ n =>
      rw [rem] at last
      refine ⟨_,_,by omega,steps,?_⟩
      cases last with
      | read bad => exact .inl bad
      | define seen bad => exact .inr ⟨_,_,seen,bad⟩
  · rintro ⟨log,m,lt,trail,bad⟩
    refine ⟨_,_,Nat.le_of_lt lt,trail,?_⟩
    rw [show len - log.length = (len - log.length - 1) + 1 by omega]
    rcases bad with bad|⟨_,_,seen,bad⟩
    · exact .read bad
    · exact .define seen bad

theorem scan_ok : scan δ a 0 len 0 h final (.ok v) ↔
    (∃ log, log.length = len ∧ Prefix δ a 0 0 h log final ∧ v = a.mode.finish) ∨
    ∃ log m k x answer b, log.length < len ∧ Prefix δ a 0 0 h log m ∧
      a.mode = .test (!b) ∧ probe δ a log.length m final (.ok (.hit k x answer)) ∧
      answer.toBoolean a.realm.options.web = b ∧ v = .boolean b := by
  rw [scan_iff]
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨log,m,bound,steps,last⟩
    cases rem : len - log.length with
    | zero =>
      rw [rem] at last
      cases last
      exact .inl ⟨_,by omega,steps,rfl⟩
    | succ n =>
      rw [rem] at last
      cases last with
      | decisive seen stored last =>
        obtain ⟨k,x,ans,rfl,mode,truth⟩ := decisive_iff.mp last
        simp only [write,mode,success] at stored
        cases stored.1
        exact .inr ⟨_,_,_,_,_,_,by omega,steps,mode,seen,truth,rfl⟩
  · rintro (⟨log,rfl,steps,rfl⟩|⟨log,m,k,x,ans,b,lt,steps,mode,seen,truth,rfl⟩)
    · exact ⟨_,_,Nat.le_refl _,steps,by rw [Nat.sub_self]; exact .exhausted⟩
    · refine ⟨_,_,Nat.le_of_lt lt,steps,?_⟩
      rw [show len - log.length = (len - log.length - 1) + 1 by omega]
      exact .decisive seen (by rw [write,mode]; exact ⟨rfl,rfl⟩)
        (decisive_iff.mpr ⟨_,_,_,rfl,mode,truth⟩)

end Ecma262.Runtime.ArrayCallbacks
