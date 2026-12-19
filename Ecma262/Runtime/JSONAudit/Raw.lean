module

public import Ecma262.Runtime.JSONAudit.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAudit
open JSON
open WeakConstructors (enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {o fn root context result err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {s : JSString}
  {source : JSString} {value : Value}

open JSON.Raw

def empty (r : Realm) : Cell := {base := Ordinary.create (some r.objectProto)}

def field (r : Realm) (k : Key) (value : Value) : Cell :=
  {base := (Ordinary.create (some r.objectProto)).put k ⟨.data value true,true,true⟩}

def afterWrap (h : Heap) (r : Realm) (wrapper : ObjectId) (value : Value) :=
  (h.set wrapper (empty r)).set wrapper (field r (.str JSString.empty) value)

private theorem allocate (r : Realm) (h : Heap) (o : ObjectId) (s : JSString)
    (fresh : h.objects o = none) :
    Runs (ecmaDispatch r) h (create s) (after h o s) (.ok (.object o)) := by
  let h₁ := h.set o blank
  let h₂ := h₁.set o (filled s)
  let h₃ := h₂.set o (prevented s)
  have a : h₁.objects o = some blank := Heap.get_set _ _ _
  have b : h₂.objects o = some (filled s) := Heap.get_set _ _ _
  have c : h₃.objects o = some (prevented s) := Heap.get_set _ _ _
  refine .step (.alloc fresh) ?_
  refine .step (.invoke a (body := saveChange o blank (true,(filled s).base)) rfl
    (.step (.write a) .done)) ?_
  refine .step (.invoke b (body := saveChange o (filled s) (true,(prevented s).base)) rfl
    (.step (.write b) .done)) ?_
  have keys : (ecmaDispatch r).body h₃.contexts o (prevented s) .ownKeys =
      some (.done [key "rawJSON"]) := by
    change some (Program.done (prevented s).base.ownPropertyKeys) = _
    rw [raw_keys _ rfl]
  refine .step (.invoke c keys .done) ?_
  refine .step (.invoke c (body := .done (some ⟨.data (.string s) true,true,true⟩)) rfl .done) ?_
  exact .step (.invoke c (body := saveChange o (prevented s) (true,(frozen s).base)) rfl
    (.step (.write c) .done)) .done


private theorem serialize (r : Realm) (h : Heap) (o wrapper : ObjectId) (s : JSString)
    (present : h.objects o = some (frozen s)) (fresh : h.objects wrapper = none) :
    Runs (ecmaDispatch r) h (stringify r (.object o) .undefined .undefined)
      (afterWrap h r wrapper (.object o)) (.ok (.string s)) := by
  have distinct : o ≠ wrapper := by intro same; subst o; rw [fresh] at present; contradiction
  let base := Ordinary.create (some r.objectProto)
  let empty : Cell := {base}
  let wrapped : Cell := {base := base.put (.str JSString.empty) ⟨.data (.object o) true,true,true⟩}
  let before := h.set wrapper empty
  let next := before.set wrapper wrapped
  have initial : before.objects wrapper = some empty := Heap.get_set _ _ _
  have full : next.objects wrapper = some wrapped := Heap.get_set _ _ _
  have raw : next.objects o = some (frozen s) := by
    unfold next before
    rw [Heap.get_other _ _ _ _ distinct,Heap.get_other _ _ _ _ distinct,present]
  refine .step (.alloc fresh) ?_
  refine .step (.invoke initial (body := saveChange wrapper empty (true,wrapped.base)) rfl
    (.step (.write initial) .done)) ?_
  refine .loop (.more (next := (.deliver (some s),[])) (h' := next) ?_
    (.stop (result := some s) .done)) .done
  refine .step (response := .ok (.object o)) (h' := next)
    (.invoke full (body := ordinaryGet wrapper (.str JSString.empty) (.object wrapper)) rfl ?_) ?_
  · exact .step (.invoke full (body := .done (wrapped.base.own (.str JSString.empty))) rfl .done) .done
  refine .step (response := .ok .undefined) (h' := next)
    (.invoke raw (body := ordinaryGet o (key "toJSON") (.object o)) rfl ?_) ?_
  · exact .step (.invoke raw (body := .done none) rfl .done)
      (.step (.invoke raw (body := .done none) rfl .done) .done)
  refine .step (.read raw) ?_
  refine .step (response := .ok (.string s)) (h' := next)
    (.invoke raw (body := ordinaryGet o (key "rawJSON") (.object o)) rfl ?_) .done
  exact .step (.invoke raw (body := .done ((frozen s).base.own (key "rawJSON"))) rfl .done) .done



theorem Installed.brand (installed : Installed r h) (found : h.objects o = some c) :
    Public (ecmaDispatch r) r h .isRawJSON [.object o] h (.ok (.boolean c.isRawJSON)) :=
  installed.ok (fun _ => .step (.read found) .done) rfl

theorem Installed.raw_invalid (installed : Installed r h) (fresh : h.objects err = none)
    (bad : ¬(Grammar.JSONText.Ends s.val ∧ Grammar.JSONText.Document s.val)) :
    Public (ecmaDispatch r) r h .rawJSON [.string s]
      (h.set err (errorCell (r.errorProto (.native .syntaxError)))) (.error (.thrown (.object err))) := by
  apply installed.fault fresh
  intro fn
  change Runs _ _ (do unless rawToken s.val do return ← .raise .syntaxError
                      create s) _ _
  rw [Bool.eq_false_iff.mpr (mt (Grammar.JSONText.raw_exact _).mp bad)]
  exact .done

/-- The original code units survive both public calls without a
number-to-string or JSON quoting step, even when the source literal
rounds to the same ECMAScript value as a different token. -/
theorem Installed.raw_preserved (installed : Installed r h)
    (valid : Grammar.JSONText.Ends s.val ∧ Grammar.JSONText.Document s.val)
    (fresh : h.objects o = none) (space : h.objects root = none) (different : root ≠ o) :
    let next := Raw.after h o s
    Public (ecmaDispatch r) r h .rawJSON [.string s] next (.ok (.object o)) ∧
    next.objects o = some (frozen s) ∧
    Public (ecmaDispatch r) r next .isRawJSON [.object o] next (.ok (.boolean true)) ∧
    Public (ecmaDispatch r) r next .stringify [.object o]
      (afterWrap next r root (.object o)) (.ok (.string s)) := by
  intro next
  have extend : Installed r next := installed.after (by
    intro i live
    have ne : i ≠ o := by rintro rfl; contradiction
    simp only [next,Raw.after,Heap.get_other _ _ _ _ ne])
  have available : next.objects root = none := by
    simp only [next,Raw.after,Heap.get_other _ _ _ _ different,space]
  have live : next.objects o = some (frozen s) := Heap.get_set ..
  refine ⟨installed.ok ?_ rfl,live,extend.brand live,extend.ok ?_ rfl⟩
  · intro fn
    change Runs _ _ (do unless rawToken s.val do return ← .raise .syntaxError
                        create s) _ _
    rw [(Grammar.JSONText.raw_exact _).mpr valid]
    exact allocate r (enter h r fn) o s fresh
  · intro fn
    exact serialize r (enter next r fn) o root s live available

end Ecma262.Runtime.JSONAudit
