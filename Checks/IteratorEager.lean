import Ecma262.Runtime.Errors
import Ecma262.Runtime.IteratorEager

namespace Checks.IteratorEager
open Ecma262 Ecma262.Runtime Ecma262.Runtime.IteratorFn
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 2200

theorem counter_stops : (Number.ofInt (2^53)).add .one = Number.ofInt (2^53) := by decide +kernel

theorem negative_zero : skipCount (.number .negZero) = .ok .negZero := rfl

theorem skip_unbounded : skipCount (.number (.inf false)) = .ok (.inf false) := rfl

theorem reject_negative_infinity : skipCount (.number (.inf true)) = .error .rangeError := rfl

theorem skip_nan : skipCount (.number .nan) = .error .typeError := rfl

theorem no_skip_coercion (o : ObjectId) : skipCount (.object o) = .error .typeError := rfl

theorem max_skip : skipCount (.number (Number.ofInt (2^53-1))) = .ok (Number.ofInt (2^53-1)) := by
  rfl

theorem too_many : skipCount (.number (Number.ofInt (2^53))) = .error .rangeError := by
  rfl

theorem all_skip_finite (n : Number) (finite : n.isFinite = true) (integral : n.isIntegral = true)
    (nonneg : 0 ≤ n.intForBits) (small : n.intForBits < 2^53) :
    skipCount (.number n) = .ok n := by
  cases n <;> simp_all [Number.isFinite,skipCount]

theorem constructor_abstract (r : Realm) : iteratorConstructor r (some r.iteratorConstructor) =
    .raise .typeError := by simp [iteratorConstructor]

theorem set_home_fails (o : ObjectId) (k : Key) (v : Value) :
    setterThatIgnoresPrototypeProperties (.object o) o k v = .raise .typeError := by
  simp [setterThatIgnoresPrototypeProperties, requireObject,bind,Program.bind,Program.done]

variable {δ : Dispatch} {h h' : Heap} {obj f result : ObjectId} {c : Cell} (r : Realm)

theorem bad_predicate_closes (e : Abrupt) {error : ObjectId}
    (fresh : h.objects error = none)
    (closed : Executes δ (h.set error (errorCell (r.errorProto (.native .typeError))))
      (.invoke obj (.get (key "return") (.object obj))) h' (.error e)) :
    Runs δ h (iteratorEager r .every (.object obj) [.null]) h' (.error (.thrown (.object error))) :=
  .step (.alloc fresh) (.step closed .done)

theorem skipped_range_closes {error : ObjectId}
    (fresh : h.objects error = none)
    (closed : Executes δ (h.set error (errorCell (r.errorProto (.native .rangeError))))
      (.invoke obj (.get (key "return") (.object obj))) h' (.ok .undefined)) :
    Runs δ h (iteratorEager r .includes (.object obj) [.null,.number (.inf true)]) h'
      (.error (.thrown (.object error))) := .step (.alloc fresh) (.step closed .done)

theorem bad_separator_closes (s : SymbolId) {error : ObjectId}
    (fresh : h.objects error = none)
    (closed : Executes δ (h.set error (errorCell (r.errorProto (.native .typeError))))
      (.invoke obj (.get (key "return") (.object obj))) h' (.ok .undefined)) :
    Runs δ h (iteratorEager r .join (.object obj) [.symbol s]) h' (.error (.thrown (.object error))) :=
  .step (.alloc fresh) (.step closed .done)

theorem wrapper_forwards_primitive (wrapper : ObjectId) (cell : Cell)
    (live : h.objects wrapper = some cell)
    (slot : cell.wrappedIterator = some ⟨obj,.object f,false⟩)
    (present : h.objects f = some c) (callable : c.callable = true)
    (invokeNext : Executes δ h (.invoke f (.call (.object obj) [])) h' (.ok .null)) :
    Runs δ h (iteratorEager r .wrapNext (.object wrapper) [.boolean true]) h' (.ok .null) := by
  refine .step (.read live) ?_
  simp only [Program.bind,slot]
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  exact .step invokeNext .done

theorem dispose_discards_primitive
    (method : Executes δ h (.invoke obj (.get (key "return") (.object obj))) h (.ok (.object f)))
    (present : h.objects f = some c) (callable : c.callable = true)
    (invokeReturn : Executes δ h (.invoke f (.call (.object obj) [])) h' (.ok .null)) :
    Runs δ h (iteratorEager r .dispose (.object obj) []) h' (.ok .undefined) := by
  refine .step method (.step (.read present) ?_)
  simp only [Program.bind,callable]
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  exact .step invokeReturn .done

section Empty
variable {reducer : ObjectId} {cb : Cell}
  (function : h.objects reducer = some cb) (fn : cb.callable = true)
  (getNext : Executes δ h (.invoke obj (.get (key "next") (.object obj))) h (.ok (.object f)))
  (present : h.objects f = some c) (callable : c.callable = true)
  (next : Executes δ h (.invoke f (.call (.object obj) [])) h (.ok (.object result)))
  (done : Executes δ h (.invoke result (.get (key "done") (.object result))) h' (.ok (.boolean true)))

include function fn getNext present callable next done in
theorem empty_reduce :
    Runs δ h (iteratorEager r .reduce (.object obj) [.object reducer]) h' (.error (.fault .typeError)) := by
  refine .step (.read function) ?_
  simp only [Program.bind,fn]
  refine .step getNext (.step (.read present) ?_)
  simp only [Program.bind,callable]
  exact .step next (.step done .done)

include function fn getNext present callable next done in
theorem empty_reduce_explicit_undefined :
    Runs δ h (iteratorEager r .reduce (.object obj) [.object reducer,.undefined]) h' (.ok .undefined) := by
  refine .step (.read function) ?_
  simp only [Program.bind,fn]
  refine .step getNext (.loop (response := .ok .undefined) (h' := h') (.stop ?_) .done)
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  exact .step next (.step done .done)

end Empty
section First
variable {cb : Cell} {predicate : ObjectId} {h₁ h₂ : Heap}
  (getNext : Executes δ h (.invoke obj (.get (key "next") (.object obj))) h (.ok (.object f)))
  (present : h.objects f = some c) (callable : c.callable = true)
  (next : Executes δ h (.invoke f (.call (.object obj) [])) h (.ok (.object result)))
  (openResult : Executes δ h (.invoke result (.get (key "done") (.object result))) h (.ok (.boolean false)))
  (got : Executes δ h (.invoke result (.get (key "value") (.object result))) h₁ (.ok (.number .nan)))

include getNext present callable next openResult got in
theorem includes_nan_closes
    (closed : Executes δ h₁ (.invoke obj (.get (key "return") (.object obj))) h' (.ok .undefined)) :
    Runs δ h (iteratorEager r .includes (.object obj) [.number .nan]) h' (.ok (.boolean true)) := by
  refine .step getNext (.loop (response := .ok (.boolean true)) (h' := h') (.stop ?_) .done)
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  exact .step next (.step openResult (.step got (.step closed .done)))

include getNext present callable next openResult got in
theorem abrupt_predicate_closes (err err' : Abrupt) (error : ObjectId)
    (fresh : ∀ e, err = .fault e → h₂.objects error = none)
    (function : h.objects predicate = some cb) (fn : cb.callable = true)
    (still : h₁.objects predicate = some cb)
    (called : Executes δ h₁ (.invoke predicate (.call .undefined [.number .nan,.number .zero])) h₂ (.error err))
    (closed : Executes δ (match err with
      | .fault e => h₂.set error (errorCell (r.errorProto (.native e)))
      | _ => h₂) (.invoke obj (.get (key "return") (.object obj))) h' (.error err')) :
    Runs δ h (iteratorEager r .some (.object obj) [.object predicate]) h'
      (.error (match err with | .returned _ => err' | .fault _ => .thrown (.object error) | _ => err)) := by
  refine .step (.read function) ?_
  simp only [Program.bind,fn]
  refine .step getNext (.loop (response := .error (match err with
    | .returned _ => err' | .fault _ => .thrown (.object error) | _ => err)) (h' := h') (.abrupt ?_) ?_)
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  refine .step next (.step openResult (.step got (.step (.read still) ?_)))
  simp only [Program.bind,fn]
  cases err <;> first
    | exact .step called (.step closed .done)
    | exact .step called (.step (.alloc (fresh _ rfl)) (.step closed .done))
  cases err <;> exact .done

include getNext present callable next openResult got in
theorem find_close_error (err : Abrupt)
    (function : h.objects predicate = some cb) (fn : cb.callable = true)
    (still : h₁.objects predicate = some cb)
    (called : Executes δ h₁ (.invoke predicate (.call .undefined [.number .nan,.number .zero])) h₂
      (.ok (.boolean true)))
    (closed : Executes δ h₂ (.invoke obj (.get (key "return") (.object obj))) h' (.error err)) :
    Runs δ h (iteratorEager r .find (.object obj) [.object predicate]) h' (.error err) := by
  refine .step (.read function) ?_
  simp only [Program.bind,fn]
  refine .step getNext (.loop (response := .error err) (h' := h') (.abrupt ?_) .done)
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  refine .step next (.step openResult (.step got (.step (.read still) ?_)))
  simp only [Program.bind,fn]
  exact .step called (.step closed .done)

include getNext present callable in
theorem next_throws_without_close (err : Abrupt)
    (abrupt : Executes δ h (.invoke f (.call (.object obj) [])) h' (.error err)) :
    Runs δ h (iteratorEager r .toArray (.object obj) []) h' (.error err) := by
  refine .step getNext (.loop (response := .error err) (h' := h') (.abrupt ?_) .done)
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  exact .step abrupt .done

end First
end Checks.IteratorEager
