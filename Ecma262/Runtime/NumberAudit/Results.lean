module

public import Ecma262.Runtime.NumberAudit.Effects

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

/-- Effects other than the initial receiver check consist of at most one
ToNumber conversion and a heap-pure numerical calculation. In the skipped
branches the dummy Number is unused. -/
def argumentStep (δ : Dispatch) (r : Realm) (arg : Value) : Method → Effect Number
  | .locale | .value => success .nan
  | .precision | .string =>
    if arg = .undefined then success .nan else coercion δ (toNumber r.options arg)
  | .fixed | .exponential => coercion δ (toNumber r.options arg)

def calculate (r : Realm) (op : Method) (x : Number) (arg : Value) (y : Number) : Effect Value :=
  match op with
  | .value => success (.number x)
  | .locale => localized r.localeFormatPolicy.number x
  | .string => if arg = .undefined then standard x else radix x y
  | .fixed => fixed x (count y)
  | .precision => if arg = .undefined then standard x else precision x (count y)
  | .exponential => exponential x arg (count y)

theorem stages :
    body δ r op arg x =
      followed (argumentStep δ r arg op) (calculate r op x arg) := by
  unfold calculate
  cases op <;> by_cases omitted : arg = .undefined <;>
    simp only [body,argumentStep,omitted,↓reduceIte,followed_success] <;> rfl

def within (lower : Nat) : Extended → Prop
  | .finite z => lower ≤ z ∧ z ≤ 100
  | .inf _ => False

def allowed (op : Method) (x : Number) (arg : Value) (y : Number) : Prop :=
  match op with
  | .fixed => within 0 (count y)
  | .exponential => x.isFinite = false ∨ within 0 (count y)
  | .precision => arg = .undefined ∨ x.isFinite = false ∨ within 1 (count y)
  | .string => arg = .undefined ∨
      (y.isFinite = true ∧ 2 ≤ y.intForBits ∧ y.intForBits ≤ 36)
  | .locale | .value => True

def limit : Method → Nat
  | .fixed => 123
  | .precision | .exponential => 108
  | .string => 1132
  | .locale => 2^53 - 1
  | .value => 0

def size : Value → Nat
  | .string s => s.val.length
  | _ => 0

/-- Totality, absence of hidden effects, and a length bound for every
permitted rendering. A missing fresh identity may still prevent a public
RangeError from being materialized outside this pure phase. -/
structure Result (p : Effect Value) (ok : Prop) (bound : Nat) : Prop where
  reject : ¬ ok → p = failure .rangeError
  total : ok → ∀ h, ∃ v, p h h (.ok v)
  pure : ∀ {h f out}, p h f out → f = h
  successful : ∀ {h f out}, p h f out → ok → ∃ v, out = .ok v ∧ size v ≤ bound

variable {P : JSString → Prop} {bound : Nat} {ok : Prop} {p : Effect Value}

theorem Result.rendered (admitted : ok) (existsText : ∃ s, P s)
    (bounded : ∀ s, P s → s.val.length ≤ bound) : Result (render P) ok bound := by
  obtain ⟨s,rep⟩ := existsText
  refine ⟨fun no => False.elim (no admitted),fun _ _ => ⟨_,rfl,_,rep,rfl⟩,
    fun go => go.1,?_⟩
  rintro _ _ _ ⟨_,t,valid,rfl⟩ _
  exact ⟨_,rfl,bounded _ valid⟩

theorem Result.constant (admitted : ok) (fit : size v ≤ bound) :
    Result (success v) ok bound :=
  ⟨fun no => False.elim (no admitted),fun _ _ => ⟨v,rfl,rfl⟩,
    fun go => go.1,fun go _ => ⟨v,go.2,fit⟩⟩

theorem Result.bad (bad : ¬ ok) : Result (failure .rangeError) ok bound :=
  ⟨fun _ => rfl,fun good => False.elim (bad good),fun go => go.1,
    fun _ good => False.elim (bad good)⟩

theorem Result.decimal (admitted : ok) (fits : 25 ≤ bound) : Result (standard x) ok bound :=
  .rendered admitted (Number.ToString.total ..)
    (fun _ repr => Nat.le_trans repr.decimal_length_le fits)

theorem Result.in_range (q : Nat → Effect Value) (n : Extended) (low : Nat)
    (eq : ok ↔ within low n)
    (each : ∀ i, low ≤ i → i ≤ 100 → ok → Result (q i) ok bound) :
    Result (permitted low n q) ok bound := by
  cases n with
  | inf => exact .bad (fun good => eq.mp good)
  | finite z =>
    simp only [within] at eq
    simp only [permitted]
    split
    · exact each z.toNat (by omega) (by omega) (eq.mpr (by assumption))
    · exact .bad (fun good => by have := eq.mp good; omega)

theorem validFixed (x : Number) (n : Extended) :
    Result (fixed x n) (within 0 n) 123 := by
  unfold fixed
  apply Result.in_range _ _ _ Iff.rfl
  intro i _ hi allowed
  cases x with
  | nan | inf => exact .decimal allowed (by decide)
  | finite neg m =>
    simp only
    split
    · apply Result.rendered allowed
      · obtain ⟨s,fmt⟩ := Number.ToString.total (.finite false m) decimal
        exact ⟨⟨_,Nat.lt_of_le_of_lt (fallback_bounded neg m fmt) (by decide)⟩,s,fmt,rfl⟩
      · rintro s ⟨ds,rep,eq⟩
        rw [eq]
        exact Nat.le_trans (fallback_bounded _ _ rep) (by decide)
    · rename_i small
      have b := fixed_bounded neg m i hi (Nat.lt_of_not_ge small)
      apply Result.rendered allowed
      · exact ⟨⟨_,Nat.lt_of_le_of_lt b (by decide)⟩,_,(fixed_layout_iff ..).mpr rfl,rfl⟩
      · rintro s ⟨ds,lay,eq⟩
        rw [eq,(fixed_layout_iff ..).mp lay]
        exact b

theorem validExponential (x : Number) (arg : Value) (n : Extended) :
    Result (exponential x arg n) (x.isFinite = false ∨ within 0 n) 108 := by
  cases x with
  | nan | inf => exact .decimal (.inl rfl) (by decide)
  | finite neg m =>
    simp only [exponential,Number.isFinite,Bool.true_eq_false,false_or]
    apply Result.in_range _ _ _ Iff.rfl
    intro i _ hi ok
    split
    · rename_i short
      apply Result.rendered ok
      · obtain ⟨w,fmt⟩ := Number.Numeral.shortest_exists decimal m short.2
        exact ⟨⟨_,Nat.lt_of_le_of_lt (shortest_bounded neg m short.2 fmt) (by decide)⟩,
          _,(shortest_layout_iff ..).mpr ⟨_,fmt,rfl⟩,rfl⟩
      · rintro s ⟨ds,lay,eq⟩
        obtain ⟨_,fmt,rfl⟩ := (shortest_layout_iff ..).mp lay
        rw [eq]
        exact Nat.le_trans (shortest_bounded _ _ short.2 fmt) (by decide)
    · have b := exponential_bounded neg m i hi
      apply Result.rendered ok
      · exact ⟨⟨_,Nat.lt_of_le_of_lt b (by decide)⟩,_,(exponential_layout_iff ..).mpr rfl,rfl⟩
      · rintro s ⟨ds,lay,eq⟩
        rw [eq,(exponential_layout_iff ..).mp lay]
        exact b

theorem validPrecision (x : Number) (n : Extended) :
    Result (precision x n) (x.isFinite = false ∨ within 1 n) 108 := by
  cases x with
  | nan | inf => exact .decimal (.inl rfl) (by decide)
  | finite neg m =>
    simp only [precision,Number.isFinite,Bool.true_eq_false,false_or]
    apply Result.in_range _ _ _ Iff.rfl
    intro i lo hi ok
    have b := precision_bounded neg m i lo hi
    apply Result.rendered ok
    · exact ⟨⟨_,Nat.lt_of_le_of_lt b (by decide)⟩,_,(precision_layout_iff _ _ lo _).mpr rfl,rfl⟩
    · rintro s ⟨ds,lay,eq⟩
      rw [eq,(precision_layout_iff _ _ lo _).mp lay]
      exact b


theorem result : Result (calculate r op x arg y) (allowed op x arg y) (limit op) := by
  cases op with
  | fixed => exact validFixed ..
  | exponential => exact validExponential ..
  | precision =>
    by_cases absent : arg = .undefined
    · simp only [calculate,allowed,absent,ite_true,true_or]
      exact .decimal trivial (by decide)
    · simp only [calculate,allowed,absent,ite_false,false_or]
      exact validPrecision ..
  | value => exact .constant trivial (Nat.le_refl _)
  | locale =>
    simp only [calculate,allowed,localized]
    split
    · exact .decimal trivial (by decide)
    · rename_i render _
      apply Result.constant trivial
      change (render x).val.val.length ≤ 2^53 - 1
      exact Nat.le_sub_one_of_lt (render x).val.property
  | string =>
    by_cases absent : arg = .undefined
    · simp only [calculate,allowed,absent,ite_true,true_or]
      exact .decimal trivial (by decide)
    · simp only [calculate,allowed,absent,ite_false,false_or,radix]
      split
      · exact .rendered (by assumption) (Number.ToString.total ..)
          (fun _ repr => repr.length_le)
      · exact .bad (by assumption)

theorem Result.error (spec : Result p ok bound) :
    p h final (.error reason) ↔ ¬ok ∧ final = h ∧ reason = .fault .rangeError := by
  by_cases good : ok
  · constructor
    · intro go
      obtain ⟨_,bad,_⟩ := spec.successful go good
      contradiction
    · exact fun no => (no.1 good).elim
  · simp [spec.reject good,ReferenceRecords.failure,good]

theorem Result.normal (spec : Result p ok bound) (go : p h final (.ok v)) :
    ok ∧ final = h ∧ size v ≤ bound := by
  have good : ok := by
    apply Classical.byContradiction
    intro no
    rw [spec.reject no] at go
    cases go.2
  obtain ⟨_,eq,small⟩ := spec.successful go good
  cases eq
  exact ⟨good,spec.pure go,small⟩

def unboxed (h : Heap) (recv : Value) (x : Number) :=
  recv = .number x ∨
    ∃ o c, recv = .object o ∧ h.objects o = some c ∧ c.primitive = some (.number x)

def wrong (h : Heap) (recv : Value) :=
  match recv with
  | .number _ => False
  | .object o => ∃ c, h.objects o = some c ∧ ∀ x, c.primitive ≠ some (Box.number x)
  | _ => True

def brand : Option Box → Effect Number
  | some (.number x) => success x
  | _ => failure .typeError

theorem object_receiver (o : ObjectId) :
    receiver (.object o) = followed (objectSlot o) (fun c => brand c.primitive) := by
  simp only [receiver]
  congr 1

theorem brand_ok (b : Option Box) :
    brand b h final (.ok x) ↔ final = h ∧ b = some (.number x) := by
  cases b with
  | none => simp [brand,ReferenceRecords.failure]
  | some b => cases b <;> simp [brand,success,ReferenceRecords.failure,eq_comm]

theorem brand_bad (b : Option Box) :
    brand b h final (.error reason) ↔ final = h ∧
      (∀ x, b ≠ some (Box.number x)) ∧ reason = .fault .typeError := by
  cases b with
  | none => simp [brand,ReferenceRecords.failure]
  | some b => cases b <;> simp [brand,success,ReferenceRecords.failure]

theorem receiver_normal : receiver recv h final (.ok x) ↔ final = h ∧ unboxed h recv x := by
  cases recv with
  | object o =>
    simp only [object_receiver,followed_ok,objectSlot,brand_ok,unboxed,reduceCtorEq,false_or,
      Value.object.injEq,Except.ok.injEq]
    grind
  | _ => simp [receiver,unboxed,success,ReferenceRecords.failure,eq_comm]

theorem receiver_error :
    receiver recv h final (.error reason) ↔
    final = h ∧ wrong h recv ∧ reason = .fault .typeError := by
  cases recv with
  | object o =>
    simp only [object_receiver,followed_error,objectSlot,wrong,brand_bad,reduceCtorEq,
      Except.ok.injEq]
    grind
  | _ => simp [receiver,wrong,success,ReferenceRecords.failure]

theorem normal :
    behavior δ r op recv arg h final (.ok v) ↔
      ∃ x y, unboxed h recv x ∧ argumentStep δ r arg op h final (.ok y) ∧
        allowed op x arg y ∧ calculate r op x arg y final final (.ok v) := by
  simp only [behavior,stages,followed_ok,receiver_normal]
  constructor
  · rintro ⟨_,x,⟨rfl,brand⟩,_,y,action,go⟩
    obtain ⟨good,rfl,_⟩ := result.normal go
    exact ⟨x,y,brand,action,good,go⟩
  · rintro ⟨x,y,brand,action,_,go⟩
    exact ⟨_,x,⟨rfl,brand⟩,_,y,action,go⟩

theorem abrupt :
    behavior δ r op recv arg h final (.error reason) ↔
      (final = h ∧ wrong h recv ∧ reason = .fault .typeError) ∨
      ∃ x, unboxed h recv x ∧
        (argumentStep δ r arg op h final (.error reason) ∨
        ∃ y, argumentStep δ r arg op h final (.ok y) ∧
          ¬allowed op x arg y ∧ reason = .fault .rangeError) := by
  simp only [behavior,stages,followed_error,receiver_normal,receiver_error,result.error]
  constructor
  · rintro (bad|⟨_,x,⟨rfl,brand⟩,action|⟨_,y,action,no,rfl,eq⟩⟩)
    · exact .inl bad
    · exact .inr ⟨_,brand,.inl action⟩
    · exact .inr ⟨_,brand,.inr ⟨_,action,no,eq⟩⟩
  · rintro (bad|⟨_,brand,action|⟨_,action,no,eq⟩⟩)
    · exact .inl bad
    · exact .inr ⟨_,_,⟨rfl,brand⟩,.inl action⟩
    · exact .inr ⟨_,_,⟨rfl,brand⟩,.inr ⟨_,_,action,no,rfl,eq⟩⟩

end Ecma262.Runtime.NumberAudit
