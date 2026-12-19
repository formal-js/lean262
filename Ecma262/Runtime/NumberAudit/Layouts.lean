module

public import Ecma262.Runtime.NumberAudit.Installation
public import Ecma262.Runtime.WeakConstructors.Dispatch
public import Ecma262.Runtime.FormattingProof
public import Ecma262.Runtime.OperatorsAudit.Binary

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.NumberAudit
open NumberFormat ReferenceRecords
open WeakConstructors (Entry enter wrap)
open OperatorsAudit (coercion run_coercion followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {x y : Number} {m : Magnitude}
local notation "dispatch" => ecmaDispatch initial opts host policy

def render (P : JSString → Prop) : Effect Value :=
  fun start stop out => stop = start ∧ ∃ s, P s ∧ out = .ok (.string s)

def signed (neg : Bool) (m : Magnitude) (P : Units → Prop) (s : JSString) :=
  ∃ ds, P ds ∧ s.val = sign neg m ++ ds

def standard (x : Number) (base : Radix := decimal) : Effect Value :=
  render (x.ToString base)

def fallback (neg : Bool) (m : Magnitude) (s : JSString) :=
  ∃ text, Number.ToString (.finite false m) decimal text ∧ s.val = sign neg m ++ text.val

private def rendering : {α : Type} → Command α → Effect α
  | _, .format .. => OperatorsAudit.witness _
  | _, .shortestDecimal .. => OperatorsAudit.witness _
  | _, .string us => fun h final out => final = h ∧ ∃ len, out = .ok ⟨us,len⟩
  | _, _ => fun _ _ _ => True

private theorem event {cmd : Command α} (go : Executes δ h cmd final out) :
    rendering cmd h final out := by
  cases go <;> first | exact True.intro | exact ⟨rfl,_,rfl⟩

theorem intrinsic (base : Radix) (x : Number) :
    run δ (do return .string (← Program.issue (.format x base)).val) = standard x base := by
  funext h final out
  apply propext
  constructor
  · intro go
    cases go with
    | step cmd tail =>
      obtain ⟨rfl,s,rfl⟩ := event cmd
      cases tail
      exact ⟨rfl,s.val,s.property,rfl⟩
  · rintro ⟨rfl,s,rep,rfl⟩
    exact .step (.format rep) .done

theorem default_string (x : Number) :
    run δ (do return .string (← formatDecimal x)) = standard x := by
  simp only [formatDecimal,Bind.bind,Program.bind_assoc]
  exact intrinsic (δ := δ) decimal x

theorem assembled (us : Units) :
    run δ (do return .string (← buildString us)) = render (fun s => s.val = us) := by
  funext h final out
  apply propext
  constructor
  · intro go
    cases go with
    | step cmd tail =>
      obtain ⟨rfl,len,rfl⟩ := event cmd
      cases tail
      exact ⟨rfl,⟨us,len⟩,rfl,rfl⟩
  · rintro ⟨rfl,⟨_,len⟩,rfl,rfl⟩
    exact .step (.string len) .done

theorem build_fixed (n : Bool) (m : Magnitude) (f : Nat) :
    run δ (do return .string (← buildString (sign n m ++ fixedUnits m f))) =
    render (signed n m (FixedLayout m f)) := by
  rw [assembled]
  unfold signed
  simp only [fixed_layout_iff,exists_eq_left]

theorem build_precision (n : Bool) (m : Magnitude) (p : Nat) (pos : 1 ≤ p) :
    run δ (do return .string (← buildString (sign n m ++ precisionUnits m p))) =
    render (signed n m (PrecisionLayout m p)) := by
  rw [assembled]
  unfold signed
  simp only [precision_layout_iff _ _ pos,exists_eq_left]

theorem build_exponential (n : Bool) (m : Magnitude) (f : Nat) :
    run δ (do return .string (← buildString (sign n m ++ exponentialUnits m f))) =
    render (signed n m (ExponentialLayout m f)) := by
  rw [assembled]
  unfold signed
  simp only [exponential_layout_iff,exists_eq_left]

theorem build_shortest (n : Bool) (m : Magnitude) :
    run δ (do
      let ds ← shortestExponential m
      return .string (← buildString (sign n m ++ ds))) =
    render (signed n m (ShortestLayout m)) := by
  funext h final out
  apply propext
  constructor
  · intro go
    cases go with
    | step cmd tail =>
      obtain ⟨rfl,w,rfl⟩ := event cmd
      cases tail with
      | step build done =>
        obtain ⟨rfl,len,rfl⟩ := event build
        cases done
        exact ⟨rfl,⟨_,len⟩,⟨_,(shortest_layout_iff _ _).mpr ⟨_,w.property,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨rfl,s,⟨ds,layout,eq⟩,rfl⟩
    refine (shortest_runs_iff _ _ _ _).mpr layout |>.bind_normal ?_
    rw [← eq]
    exact .step (.string s.property) .done

theorem build_fallback (n : Bool) (m : Magnitude) :
    run δ (do
      let s ← formatDecimal (.finite false m)
      return .string (← buildString (sign n m ++ s.val))) =
    render (fallback n m) := by
  funext h final out
  apply propext
  constructor
  · intro go
    cases go with
    | step cmd tail =>
      obtain ⟨rfl,w,rfl⟩ := event cmd
      cases tail with
      | step build done =>
        obtain ⟨rfl,len,rfl⟩ := event build
        cases done
        exact ⟨rfl,⟨_,len⟩,⟨_,w.property,rfl⟩,rfl⟩
  · rintro ⟨rfl,⟨_,len⟩,⟨s,rep,eq⟩,rfl⟩
    dsimp only at eq
    subst_vars
    exact .step (.format rep) (.step (.string len) .done)

end Ecma262.Runtime.NumberAudit
