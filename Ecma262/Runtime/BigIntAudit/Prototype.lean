module

public import Ecma262.Runtime.BigIntAudit.Width
public import Ecma262.Runtime.BigIntAudit.Positional

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BigIntAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {fn err o : ObjectId}
  {op : Method} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv value bits radix : Value} {w : Nat} {z : Int}

open ReferenceRecords OperatorsAudit

namespace Prototype

def unbox : Value → Effect Int
  | .bigint z => success z
  | .object o => followed (objectSlot o) fun c =>
    match c.primitive with
    | some (.bigint z) => success z
    | _ => ReferenceRecords.failure .typeError
  | _ => ReferenceRecords.failure .typeError

theorem unbox_exact : run δ (thisBigIntValue recv) = unbox recv := by
  cases recv <;> simp only [thisBigIntValue,unbox,Bind.bind,run_bind,run_read,run_raise,
    show @Pure.pure Program _ _ = @Program.done _ from rfl,run_done]
  apply congrArg (followed _)
  funext c
  cases c.primitive with
  | none => exact run_raise _
  | some v => cases v <;> first | exact run_done _ | exact run_raise _

def Branded (h : Heap) (recv : Value) (z : Int) : Prop :=
  recv = .bigint z ∨ ∃ o c, recv = .object o ∧ h.objects o = some c ∧ c.primitive = some (.bigint z)

theorem receiver_ok :
    unbox recv h final (.ok z) ↔ final = h ∧ Branded h recv z := by
  cases recv <;> simp only [unbox,followed_ok,objectSlot,success,ReferenceRecords.failure,Branded] <;>
    try (simp [eq_comm])
  constructor
  · rintro ⟨_,c,⟨found,rfl⟩,rest⟩
    cases eq : c.primitive with
    | none => simp [eq,ReferenceRecords.failure] at rest
    | some v =>
      cases v <;> simp [eq,ReferenceRecords.failure,success] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact ⟨rfl,_,found,eq⟩
  · rintro ⟨rfl,c,found,branded⟩
    exact ⟨_,c,⟨found,rfl⟩,by rw [branded]; exact ⟨rfl,rfl⟩⟩

theorem object_unbox (live : h.objects o = some c) :
    unbox (.object o) h final out ↔ final = h ∧ out = (match c.primitive with
      | some (.bigint z) => .ok z
      | _ => .error (.fault .typeError)) := by
  simp [unbox,followed,objectSlot,live, and_assoc]
  cases c.primitive with
  | none => simp [ReferenceRecords.failure,eq_comm]
  | some v => cases v <;> simp [success,ReferenceRecords.failure,eq_comm]

/-- A valid radix is truncated toward zero before the interval test.
Nonfinite numbers never pass SnapToInteger, even NaN. -/
def baseCheck (n : Number) : Effect Radix :=
  if valid : n.isFinite = true ∧ 2 ≤ n.intForBits ∧ n.intForBits ≤ 36 then
    success ⟨n.intForBits.toNat,by omega⟩
  else ReferenceRecords.failure .rangeError

def radixEffect (δ : Dispatch) (r : Realm) (arg : Value) : Effect Radix :=
  if arg = .undefined then success decimal
  else followed (coercion δ (toNumber r.options arg)) baseCheck

theorem radix_exact :
    run δ (integerRadix r radix) = radixEffect δ r radix := by
  by_cases absent : radix = .undefined
  · subst radix; simp [integerRadix,radixEffect]; exact run_done _
  simp only [integerRadix,radixEffect,absent,ite_false,snapToInteger,Bind.bind,
    interpret_bind,Program.bind_assoc,run_bind,run_coercion]
  apply congrArg (followed _)
  funext n
  by_cases ok : n.isFinite = true ∧ 2 ≤ n.intForBits ∧ n.intForBits ≤ 36
  · rw [baseCheck,dite_eq_left ok]
    have lo : ¬n.intForBits < 2 := by omega
    have hi : ¬n.intForBits > 36 := by omega
    simp only [ok.1,Bool.not_true,Bool.false_and,Bool.or_false,Bool.false_eq_true,ite_false,
      Option.any,decide_eq_false lo,decide_eq_false hi]
    rw [← run_coercion,← run_bind]
    change run _ (if p : 2 ≤ n.intForBits ∧ n.intForBits ≤ 36 then
      Program.done (⟨n.intForBits.toNat,by omega⟩ : Radix) else required none) = _
    rw [dite_eq_left ok.2,run_done]
  · rw [baseCheck,dite_eq_right ok]
    simp only [Bool.false_and,Bool.or_false,Option.any,Bool.not_eq_true',Bool.or_eq_true,decide_eq_true_eq]
    split
    · exact followed_failure .rangeError _
    · split
      · exact followed_failure .rangeError _
      · rename_i fin bounds
        have finite : n.isFinite = true := by cases p : n.isFinite <;> simp_all
        exact False.elim (ok ⟨finite,by omega⟩)

def text (z : Int) (b : Radix) : Effect JSString := fun h final out =>
  final = h ∧ ∃ s, Signed z b s ∧ out = .ok s

private def observed : {α : Type} → Command α → Effect α
  | _,.bigText .. => witness _
  | _,_ => fun _ _ _ => True

private theorem observe {cmd : Command α} (step : Executes δ h cmd final out) :
    observed cmd h final out := by
  cases step <;> try exact True.intro
  exact ⟨rfl,_,rfl⟩

theorem text_steps (z : Int) (b : Radix) :
    run δ (do return (← Program.issue (.bigText z b)).val) = text z b := by
  funext h final out
  apply propext
  constructor
  · intro runs
    cases runs with
    | step cmd tail =>
      obtain ⟨rfl,⟨s,repr⟩,rfl⟩ := observe cmd
      cases tail
      exact ⟨rfl,s,spelling.mp repr,rfl⟩
  · rintro ⟨rfl,s,proof,rfl⟩
    exact .step (.bigText (spelling.mpr proof)) .done

def localized : LocaleNotation Int → Int → Effect JSString
  | .decimal, z => text z decimal
  | .localized _ render,z => success (render z).val

theorem locale_steps (p : LocaleNotation Int) (z : Int) :
    run δ (LocaleFormat.renderBigInt p z) = localized p z := by
  cases p
  · exact text_steps _ _
  · exact run_done _

def formatted (δ : Dispatch) (r : Realm) (recv radix : Value) : Effect Value :=
  followed (unbox recv) fun n => followed (radixEffect δ r radix) fun b =>
    followed (text n b) (fun s => success (.string s))

def locale (r : Realm) (recv : Value) : Effect Value :=
  followed (unbox recv) fun n =>
    followed (localized r.localeFormatPolicy.bigint n) (fun s => success (.string s))

def valueOf (recv : Value) : Effect Value :=
  followed (unbox recv) fun n => success (.bigint n)

theorem formatted_steps : run δ (bigintToString r recv radix) = formatted δ r recv radix := by
  simp only [bigintToString,Bind.bind,run_bind,unbox_exact,radix_exact,formatted]
  apply congrArg (followed _)
  funext n
  apply congrArg (followed _)
  funext b
  rw [← text_steps (δ := δ)]
  simp only [Bind.bind,run_bind,show @Pure.pure Program _ _ = @Program.done _ from rfl,run_done]
  funext h final out
  apply propext
  simp only [followed,success]
  grind

theorem locale_method : run δ (LocaleFormat.bigint r recv) = locale r recv := by
  simp only [LocaleFormat.bigint,Bind.bind,run_bind,unbox_exact,locale_steps,locale,
    show @Pure.pure Program _ _ = @Program.done _ from rfl,run_done]

theorem value_method : run δ (do return .bigint (← thisBigIntValue recv)) = valueOf recv := by
  simp only [Bind.bind,run_bind,unbox_exact,valueOf,
    show @Pure.pure Program _ _ = @Program.done _ from rfl,run_done]

theorem normal :
    formatted δ r recv radix h final (.ok v) ↔
      ∃ n b s, Branded h recv n ∧ radixEffect δ r radix h final (.ok b) ∧ Signed n b s ∧
        v = .string s := by
  simp only [formatted,followed_ok,receiver_ok,text,success]
  grind

theorem abrupt :
    formatted δ r recv radix h final (.error e) ↔
      unbox recv h final (.error e) ∨
        ∃ n, Branded h recv n ∧ radixEffect δ r radix h final (.error e) := by
  simp [formatted,followed_error,receiver_ok,text,success]
  grind

end Prototype
end Ecma262.Runtime.BigIntAudit
