import Ecma262.Runtime.RegExpExecAudit

namespace Checks.RegExpExecAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpExecAudit
open RegExpPublic (Installed Link)
open PromiseAudit (Code)
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option exponentiation.threshold 2200

variable {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id hook yes : ObjectId}
    {h f : Heap} {s : JSString} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Same installed realm, same unbranded receiver and same argument.
Only the borrowed test call reaches the three mutating callbacks. -/
theorem borrowed (ok : Installed r h) (pop : Code r h hook (.array .pop))
    (target : h.objects obj = some (Order.source r hook (.string s)))
    (fresh : h.objects id = none) :
    ∃ exec test, Link r h .exec exec ∧ Link r h .test test ∧
      Runs dispatch h (call (.object exec) (.object obj) [.object obj])
        (h.set id (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object id))) ∧
      Runs dispatch h (call (.object test) (.object obj) [.object obj])
        (Order.result h r obj hook (.string s)) (.ok (.boolean false)) := by
  obtain ⟨exec,e⟩ := ok.members .exec rfl
  obtain ⟨test,t⟩ := ok.members .test rfl
  have bad : Reject h .exec (.object obj) := ⟨rfl,_,target,rfl⟩
  exact ⟨_,_,e,t,(reject_iff (op := .exec) e.code bad).mpr ⟨_,fresh,rfl,rfl⟩,
    Order.three_pops pop target t.code⟩

theorem converted_symbol (ok : Installed r h) (pop : Code r h hook (.array .pop))
    (target : h.objects obj = some (Order.source r hook (.symbol sym)))
    (fresh : h.objects id = none) :
    ∃ fn, Link r h .test fn ∧ Runs dispatch h (call (.object fn) (.object obj) [.object obj])
      ((Order.changed h r obj hook (.symbol sym)).set id (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object id))) := by
  obtain ⟨fn,t⟩ := ok.members .test rfl
  exact ⟨fn,t,Order.symbol pop target t.code fresh⟩

theorem nested (test : Link r h .test fn) (pop : Code r h hook (.array .pop))
    (constant : Code r h yes (.promiseClosure (.thunk .null false)))
    (target : h.objects obj = some (RegExpMatchAllAudit.Reentry.matcher hook fn yes))
    (fresh : h.objects id = none) :
    Runs dispatch h (call (.object fn) (.object obj) [.string s])
      ((Reentry.secondRead h obj hook fn yes).set id (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object id))) := by
  have scene : Reentry.Scene r h obj hook fn yes := ⟨target,pop,test.code,constant⟩
  exact (scene.public_error s fresh).1

open Interior (data ready input built positioned)

/-- At zero the generated empty pattern matches normally, and the
returned array is fully determined apart from the fresh object id. -/
theorem at_zero (link : Link r h .exec fn) (fresh : h.objects obj = none) :
    let start := built r h obj
    let saved := start.set obj (update (ready r) (.ofInt 0))
    Runs dispatch start (call (.object fn) (.object obj) [.string input]) f out ↔
      ∃ arr, saved.objects arr = none ∧ f = Bare.filled r input 0 0 saved arr ∧
        out = .ok (.object arr) := by
  intro start saved
  have code : Code r start fn (.regExpMethod .exec) := by
    obtain ⟨_,live,props⟩ := link.code.live
    have diff : fn ≠ obj := by rintro rfl; rw [live] at fresh; contradiction
    refine ⟨_,?_,props⟩
    simp only [start,built,RegExpInstances.afterInit,ite_true,RegExpInstances.afterAlloc,
      Heap.get_other _ _ _ _ diff,live]
  have read : Data start obj (ready r) (.number (.ofInt 0)) true := ⟨Heap.get_set ..,rfl,rfl,rfl⟩
  have bare : Bare.NoCaptures (data r.browser).pattern := by
    cases r.browser <;> exact ⟨rfl,rfl,rfl⟩
  have hit : first input (data r.browser) 0 = .hit 0 ⟨0,[]⟩ := by
    rw [first,dite_eq_right (by decide)]
    cases r.browser <;> rfl
  have go := Bare.public_hit (initial := initial) (opts := opts) (host := host) (policy := policy)
    (i := 0) code read (by decide) (slots := data r.browser) rfl bare rfl
    (by simp only [RegExp.Slots.start,RegExp.matchStart_zero]; decide) hit (f := f) (out := out)
  simp only [RegExp.Slots.start,RegExp.matchStart_zero] at go
  exact go

def frozen (r : Realm) :=
  {ready r with base := (ready r).base.put (key "lastIndex") (RegExpInstances.index (.number (.ofInt 1)) false)}

/-- With a read-only lastIndex the earlier strict write throws. Thus
this case has an outcome even at the interior UTF-16 boundary. -/
theorem frozen_interior (link : Link r h .exec fn) (live : h.objects obj = some (frozen r)) :
    Runs dispatch h (call (.object fn) (.object obj) [.string input]) f out ↔
      TypeError r h f out := by
  have read : Data h obj (frozen r) (.number (.ofInt 1)) false := ⟨live,rfl,rfl,rfl⟩
  apply Data.frozen_public (i := 1) link.code read (by decide) (slots := data r.browser) rfl rfl
  rw [(Interior.inside r.browser).2.1]
  intro eq; contradiction

theorem past_end (link : Link r h .exec fn)
    (live : h.objects obj = some (update (ready r) (.ofInt 3))) :
    Runs dispatch h (call (.object fn) (.object obj) [.string input]) f out ↔
      f = h.set obj (update (update (ready r) (.ofInt 3)) .zero) ∧ out = .ok .null := by
  have read : Data h obj (update (ready r) (.ofInt 3)) (.number (.ofInt 3)) true := ⟨live,rfl,rfl,rfl⟩
  apply Data.missed_public (i := 3) link.code read (by decide) (slots := data r.browser) rfl rfl
  rw [first,dite_eq_left (by decide)]

end Checks.RegExpExecAudit
