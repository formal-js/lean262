module

public import Ecma262.Runtime.RegExpMatchAudit.Trace

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAudit
open ReferenceRecords RegExpReplaceAudit
open DestructuringAudit (appendValue)
open DestructuringAudit.Fresh (Ready lengthAfter Contents Log lastValue ready_new
  append_iff next_length data Rendered)
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option exponentiation.threshold 2200

/-- Reachability stops just before the next dynamic exec lookup. -/
inductive AtCount (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString)
    (unicode : Bool) (array : ObjectId) (start : Heap) : Nat → Heap → Prop
  | zero : AtCount δ r obj s unicode array start 0 start
  | next (earlier : AtCount δ r obj s unicode array start i h)
      (one : hit δ r obj s unicode array i h mid text) :
      AtCount δ r obj s unicode array start (i+1) mid

/-- A frame for the one fresh array cell, only across the effectful
portions of reachable rounds. The raw Runs equivalences need no frame.
An arbitrary dispatch table is not guaranteed to respect object privacy. -/
structure Private (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString)
    (unicode : Bool) (array : ObjectId) (start : Heap) : Prop where
  exec : ∀ {i h a out}, AtCount δ r obj s unicode array start i h →
    execute δ r obj s h a out → a.objects array = h.objects array
  text : ∀ {i h a result b out}, AtCount δ r obj s unicode array start i h →
    execute δ r obj s h a (.ok (some result)) →
    matchText δ r result a b out → b.objects array = a.objects array
  advance : ∀ {i h a result b text c f out}, AtCount δ r obj s unicode array start i h →
    execute δ r obj s h a (.ok (some result)) →
    matchText δ r result a b (.ok text) →
    appendValue δ array i (.string text) b c (.ok ()) →
    advanceIfEmpty δ r obj s unicode text c f out → f.objects array = c.objects array

/-- Every write uses the decimal spelling of 𝔽(count), including
counts larger than the maximum array index or safe integer. -/
inductive Renderings : Nat → List JSString → Log → Prop
  | nil : Renderings i [] []
  | cons {i : Nat} (format : Rendered (Number.ofInt i) name)
      (later : Renderings (i+1) texts log) :
      Renderings i (text :: texts) ((name,.string text) :: log)

variable {δ : Dispatch} {r : Realm} {obj array : ObjectId} {s flags : JSString}
  {unicode : Bool} {i : Nat} {h start mid f : Heap} {texts : List JSString}
  {log : Log} {original : Cell} {v : Value} {err : Abrupt}

theorem Renderings.length (p : Renderings i texts log) : log.length = texts.length := by
  induction p <;> simp_all

theorem Renderings.entry {j : Nat} {name : JSString} {value : Value}
    (p : Renderings i texts log) (atJ : log[j]? = some (name,value)) :
    Number.ToString (Number.ofInt ((i+j : Nat) : Int)) decimal name ∧
      texts[j]?.map Value.string = some value := by
  induction p generalizing j with
  | nil => simp at atJ
  | cons format _ ih =>
    cases j
    · simp at atJ
      obtain ⟨rfl,rfl⟩ := atJ
      cases format with | choice fmt => exact ⟨fmt,rfl⟩
    · rename_i j
      have rest := ih (j := j) atJ
      rw [Nat.add_right_comm _ 1 j,Nat.add_assoc] at rest
      exact rest

theorem Prefix.contents (arrays : TemplateAudit.Arrays δ)
    (keep : Private δ r obj s unicode array start)
    (initial : AtCount δ r obj s unicode array start i h)
    (live : h.objects array = some original) (valid : Ready original (lengthAfter i))
    (p : Prefix δ r obj s unicode array i h f texts) :
    AtCount δ r obj s unicode array start (i+texts.length) f ∧
    ∃ c writes, f.objects array = some c ∧ Renderings i texts writes ∧
      Contents original c i writes := by
  induction p generalizing original with
  | nil => exact ⟨initial,_,_,live,.nil,.base valid⟩
  | cons first _ ih =>
    rename_i _ _ matched _ _ _
    have reached := initial.next first
    obtain ⟨_,_,_,_,ex,read,write,advance⟩ := first
    have present := (keep.text initial ex read).trans ((keep.exec initial ex).trans live)
    have same := keep.advance initial ex read write advance
    obtain ⟨name,format,rfl,_⟩ := (append_iff arrays present valid _ _).mp write
    have ready := (valid.install format (.string matched)).ready
    rw [next_length] at ready
    obtain ⟨finished,_,_,final,render,fields⟩ := ih reached (same.trans (Heap.get_set ..)) ready
    rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm _ _ 1]
    exact ⟨finished,_,_,final,.cons (.choice format) render,.extend valid format fields⟩

/-- Private writes yield all the exact descriptors, including any
non-index keys. For colliding large rounded keys the last write wins. -/
structure ResultArray (r : Realm) (texts : List JSString) (c : Cell) : Prop where
  ready : Ready c (min texts.length (2^32-1))
  proto : c.base.prototype = some r.arrayProto
  fields : ∃ log, Renderings 0 texts log ∧ ∀ k, k ≠ lengthKey →
    c.base.own k = (lastValue log k).map data

theorem result_of_loop (arrays : TemplateAudit.Arrays δ)
    (keep : Private δ r obj s unicode array h)
    (live : h.objects array = some (ArrayInstances.initial r 0))
    (ran : Loop (step δ r obj s unicode array) 0 h f (.ok v)) :
    ∃ texts mid c, Prefix δ r obj s unicode array 0 h mid texts ∧
      execute δ r obj s mid f (.ok none) ∧ v = answer array texts.length ∧
      f.objects array = some c ∧ ResultArray r texts c := by
  obtain ⟨mid,texts,pre,last,ret⟩ := loop_ok.mp ran
  obtain ⟨done,c,writes,found,render,info⟩ := pre.contents arrays keep .zero live (ready_new r)
  rw [Nat.zero_add] at ret
  refine ⟨_,_,_,pre,last,ret,(keep.exec done last).trans found,
    ⟨?_,info.proto,writes,render,?_⟩⟩
  · simpa only [lengthAfter,Nat.zero_add,render.length] using info.ready
  · intro k ne
    obtain ⟨_,_,_,_,_,absent⟩ := ArrayInstances.initial_properties r none (n := 0) (by decide)
    rw [info.fields k ne,absent k ne]
    cases lastValue writes k <;> rfl

/-- For ordinary arrays and the fresh-cell frame the asserted data
definition cannot fail, even after 2^32 − 1 successful iterations. -/
theorem failure_of_loop (arrays : TemplateAudit.Arrays δ)
    (keep : Private δ r obj s unicode array h)
    (live : h.objects array = some (ArrayInstances.initial r 0))
    (ran : Loop (step δ r obj s unicode array) 0 h f (.error err)) :
    ∃ texts mid, Prefix δ r obj s unicode array 0 h mid texts ∧
      (execute δ r obj s mid f (.error err) ∨
       ∃ a result, execute δ r obj s mid a (.ok (some result)) ∧
        (matchText δ r result a f (.error err) ∨
         ∃ b text c, matchText δ r result a b (.ok text) ∧
           appendValue δ array texts.length (.string text) b c (.ok ()) ∧
           advanceIfEmpty δ r obj s unicode text c f (.error err))) := by
  obtain ⟨mid,texts,pre,bad⟩ := loop_error.mp ran
  obtain ⟨done,c,writes,found,render,info⟩ := pre.contents arrays keep .zero live (ready_new r)
  refine ⟨_,_,pre,?_⟩
  rw [Nat.zero_add] at bad
  rcases bad with ex|⟨_,_,ex,bad|⟨_,_,read,bad|⟨_,write,bad⟩⟩⟩
  · exact .inl ex
  · exact .inr ⟨_,_,ex,.inl bad⟩
  · have present := (keep.text done ex read).trans ((keep.exec done ex).trans found)
    obtain ⟨_,_,_,absurd⟩ := (append_iff arrays present info.ready _ _).mp bad
    contradiction
  · exact .inr ⟨_,_,ex,.inr ⟨_,_,_,read,write,bad⟩⟩

end Ecma262.Runtime.RegExpMatchAudit
