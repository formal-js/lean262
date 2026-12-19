module

public import Ecma262.Runtime.RegExpSplitAudit.Writes

@[expose] public section

namespace Ecma262.Runtime.RegExpSplitAudit
open ReferenceRecords RegExpReplaceAudit
open RegExpSymbolFn (SplitState)
open StandardConstructors.Array (Contents fresh)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r : Realm} {a obj splitter : ObjectId}
  {h m z : Heap} {n i j k limit : Nat} {v : Value} {s : JSString}
  {unicode : Bool} {st : SplitState} {res : Result} {recv arg bound : Value}

def Post (δ : Dispatch) (r : Realm) (a : ObjectId) (limit : Nat) (i : Nat)
    (h z : Heap) : Result → Prop
  | .inl more => Log δ r a i h more.count z
  | .inr () => ∃ j ≤ limit, Log δ r a i h j z

theorem Post.prepend (first : Log δ r a i h j m) (rest : Post δ r a limit j m z res) :
    Post δ r a limit i h z res := by
  cases res with
  | inl next => exact first.thenDo rest
  | inr u =>
    obtain ⟨count,bound,writes⟩ := rest
    exact ⟨count,bound,first.thenDo writes⟩

theorem emit_log {stop : Nat} (room : st.count < limit)
    (ok : emit δ r obj a s limit st stop h z (.ok res)) :
    Post δ r a limit st.count h z res := by
  obtain ⟨_,⟨⟩,put,last⟩ := followed_ok.mp ok
  apply Post.prepend (.put put)
  split at last
  · obtain ⟨rfl,eq⟩ := last
    cases eq
    exact ⟨_,by omega,Log.same⟩
  have space : st.count+1 < limit := by omega
  obtain ⟨_,_,copied,final⟩ := followed_ok.mp last
  have size := (capture_count space copied).2.1
  obtain ⟨_,_,length,copy⟩ := followed_ok.mp copied
  have log := Log.thenDo (Log.gap (.length length)) (copy_log copy)
  split at final
  · obtain ⟨rfl,eq⟩ := final
    cases eq
    exact ⟨_,size,log⟩
  obtain ⟨rfl,eq⟩ := final
  cases eq
  exact log

theorem step_log (room : st.count < limit)
    (ok : step δ r splitter a s unicode limit st h z (.ok res)) :
    Post δ r a limit st.count h z res := by
  unfold step at ok
  split at ok
  · obtain ⟨_,⟨⟩,put,rfl,eq⟩ := followed_ok.mp ok
    cases eq
    exact ⟨_,Nat.succ_le_of_lt room,Log.put put⟩
  obtain ⟨_,⟨⟩,set,last⟩ := followed_ok.mp ok
  apply Post.prepend (.gap (.set set))
  obtain ⟨_,opt,exec,tail⟩ := followed_ok.mp last
  apply Post.prepend (.gap (.exec exec))
  cases opt with
  | none =>
    obtain ⟨rfl,eq⟩ := tail
    cases eq
    exact Log.same
  | some result =>
    obtain ⟨_,_,read,act⟩ := followed_ok.mp tail
    apply Post.prepend (.gap (.length read))
    split at act
    · obtain ⟨rfl,eq⟩ := act
      cases eq
      exact Log.same
    exact emit_log room act

theorem loop_log (safe : Safe s limit st)
    (ok : Loop (step δ r splitter a s unicode limit) st h z (.ok ())) :
    ∃ j ≤ limit, Log δ r a st.count h j z := by
  generalize reply : (Except.ok () : Outcome Unit) = out at ok
  induction ok with
  | stop last =>
    cases reply
    exact step_log safe.2.2 last
  | fail last => cases reply
  | next first rest ih =>
    obtain ⟨j,le,log⟩ := ih (progress safe first).1 reply
    exact ⟨j,le,Log.thenDo (step_log safe.2.2 first) log⟩

theorem atLimit_log (ok : atLimit δ r splitter a s unicode limit h z (.ok v)) :
    v = .object a ∧ ∃ j ≤ limit, Log δ r a 0 h j z := by
  unfold atLimit at ok
  split at ok
  · obtain ⟨rfl,eq⟩ := ok
    cases eq
    exact ⟨rfl,0,Nat.zero_le _,.same⟩
  split at ok
  · obtain ⟨_,_,ran,last⟩ := followed_ok.mp ok
    split at last
    · obtain ⟨_,⟨⟩,write,rfl,eq⟩ := followed_ok.mp last
      cases eq
      refine ⟨rfl,1,by omega,Log.thenDo (.gap (.exec ran)) (Log.put (v := .string s) ?_)⟩
      simp only [push,ArraySplice.act,←ArrayMoves.run_index (δ := δ)]
      exact .inl ⟨_,_,StandardConstructors.Generic.zeroKey _ _,write⟩
    · obtain ⟨rfl,eq⟩ := last
      cases eq
      exact ⟨rfl,0,Nat.zero_le _,.gap (.exec ran)⟩
  obtain ⟨_,⟨⟩,search,rfl,eq⟩ := followed_ok.mp ok
  cases eq
  exact ⟨rfl,loop_log ⟨Nat.le_refl _,Nat.zero_le _,Nat.pos_of_ne_zero (by assumption)⟩ search⟩

/-- Every successful result has an actual fresh-array allocation followed
by limit conversion and a bounded sequence of zero-based writes. The
conditional heap statement isolates precisely the preservation needed
between writes, even when arbitrary user callbacks are invoked. -/
theorem result (arrays : TemplateAudit.Arrays δ)
    (ran : algorithm δ r recv arg bound h z (.ok v)) :
    ∃ (a : ObjectId) (start mid : Heap) (limit : Nat) (vs : List Value) (gaps : List (Heap × Heap)), v = .object a ∧ start.objects a = none ∧
      StringAudit.splitLimit δ r bound (start.set a (ArrayInstances.initial r 0)) mid (.ok limit) ∧
      limit < 2^32 ∧ vs.length ≤ limit ∧
      Writes δ r a 0 (start.set a (ArrayInstances.initial r 0)) vs.length z vs gaps ∧
      (Kept a gaps → ∃ b, z.objects a = some b ∧ Contents r.arrayProto vs.length vs b) := by
  cases recv <;> simp only [algorithm,ReferenceRecords.failure] at ran <;> try cases ran.2
  obtain ⟨_,s,_,more⟩ := followed_ok.mp ran
  obtain ⟨_,_,_,more⟩ := followed_ok.mp more
  obtain ⟨_,_,_,more⟩ := followed_ok.mp more
  obtain ⟨_,_,_,more⟩ := followed_ok.mp more
  obtain ⟨start,_,_,more⟩ := followed_ok.mp more
  obtain ⟨_,a,⟨_,unused,rfl,eq⟩,more⟩ := followed_ok.mp more
  cases eq
  obtain ⟨mid,limit,converted,last⟩ := followed_ok.mp more
  have small := (StringAudit.split_size converted s s arg).2
  obtain ⟨value,j,le,vs,gaps,log⟩ := atLimit_log last
  have all : Writes δ r a 0 (start.set a (ArrayInstances.initial r 0)) j z vs
      ([(start.set a (ArrayInstances.initial r 0),mid)] ++ gaps) :=
    .thenDo (.gap (.bound converted)) log
  have len := all.size
  rw [Nat.zero_add] at len
  subst j
  refine ⟨a,start,mid,limit,vs,_,value,unused,converted,small,le,all,?_⟩
  intro privateArray
  exact all.dense arrays privateArray (Heap.get_set ..)
    (fresh r r.arrayProto (by decide)) rfl (by omega)

end Ecma262.Runtime.RegExpSplitAudit
