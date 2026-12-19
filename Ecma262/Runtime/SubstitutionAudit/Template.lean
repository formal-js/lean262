module

public import Ecma262.Runtime.SubstitutionAudit.Step

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open ReferenceRecords
open TemplateAudit (concatenate joined)
open CallAudit (followed_assoc)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {δ : Dispatch} {r : Realm} {s matched : JSString} {pos : Nat}
    {caps : Captures} {named : Option ObjectId} {h final : Heap}

theorem concat_ok {us : Units} {text : JSString} :
    concatenate us h final (.ok text) ↔ final = h ∧ text.val = us := by
  simp [concatenate]

theorem concat_error {us : Units} {e : Abrupt} : ¬concatenate us h final (.error e) := by
  simp [concatenate]

theorem concat_value (s : JSString) : concatenate s.val = success s := by
  funext h f out
  apply propext
  constructor
  · rintro ⟨rfl,t,eq,rfl⟩
    cases Subtype.ext eq
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,s,rfl,rfl⟩

/-- Two adjacent concatenations and a single n-ary concatenation
agree even at the String limit. If the complete output fits, then
so does its intermediate prefix. -/
theorem concat_pair (xs ys : Units) :
    (followed (concatenate xs) fun t => concatenate (t.val ++ ys)) = concatenate (xs ++ ys) := by
  funext h f out
  apply propext
  constructor
  · rintro (⟨_,t,first,last⟩ | ⟨_,bad,_⟩)
    · obtain ⟨rfl,eq⟩ := concat_ok.mp first
      rw [eq] at last
      exact last
    · exact absurd bad concat_error
  · rintro ⟨rfl,t,eq,rfl⟩
    have bound := t.property
    rw [eq,List.length_append] at bound
    exact .inl ⟨_,⟨xs,by omega⟩,concat_ok.mpr ⟨rfl,rfl⟩,concat_ok.mpr ⟨rfl,eq⟩⟩

private theorem unfold_loop (x : σ) (body : σ → Program (σ ⊕ α)) :
    run δ (Program.repeatFrom x body) = followed (run δ (body x)) (fun
      | .inl next => run δ (Program.repeatFrom next body)
      | .inr result => success result) := by
  funext h f out
  apply propext
  rw [run,Conventions.repeat_iff]
  constructor
  · intro work
    cases work with
    | stop step => exact .inl ⟨_,_,step,rfl,rfl⟩
    | abrupt step => exact .inr ⟨_,step,rfl⟩
    | more step tail => exact .inl ⟨_,_,step,Conventions.repeat_iff.mpr tail⟩
  · rintro (⟨_,next|result,step,tail⟩ | ⟨_,step,rfl⟩)
    · exact .more step (Conventions.repeat_iff.mp tail)
    · obtain ⟨rfl,rfl⟩ := tail
      exact .stop step
    · exact .abrupt step

/-- GetSubstitution 5.b–5.k. Evaluate the reference before appending
its value. Each iteration consumes the first template unit and only
the additional units selected by that reference. -/
def expand (δ : Dispatch) (r : Realm) (matched s : JSString) (pos : Nat)
    (caps : Captures) (named : Option ObjectId) (output : JSString) (remaining : Units) :
    Effect JSString :=
  match remaining with
  | [] => success output
  | a :: rest =>
    followed (reference δ r matched s pos caps named a rest) fun piece =>
    followed (concatenate (output.val ++ piece.1)) fun longer =>
    expand δ r matched s pos caps named longer (rest.drop piece.2)
termination_by remaining.length
decreasing_by simp; omega

private def round (r : Realm) (matched s : JSString) (pos : Nat) (caps : Captures)
    (named : Option ObjectId) (state : JSString × Units) :
    Program ((JSString × Units) ⊕ JSString) := do
  let (output,remaining) := state
  let a :: rest := remaining | return .inr output
  let (units,n) ← StringFn.substitutionStep r matched s pos caps named a rest
  return .inl (← buildString (output.val ++ units),rest.drop n)

private theorem round_trip (output : JSString) (remaining : Units) :
    run δ (Program.repeatFrom (output,remaining) (round r matched s pos caps named)) =
      expand δ r matched s pos caps named output remaining := by
  rw [unfold_loop]
  cases remaining with
  | nil =>
    rw [expand,show round r matched s pos caps named (output,[]) = .done (.inr output) from rfl,
      run_done,followed_success]
  | cons a rest =>
    rw [expand,show round r matched s pos caps named (output,a::rest) =
      Program.bind (StringFn.substitutionStep r matched s pos caps named a rest)
        (fun pair => Program.bind (buildString (output.val ++ pair.1))
          (fun bigger => .done (.inl (bigger,rest.drop pair.2)))) from rfl]
    simp only [run_bind,run_step,joined,run_done,followed_assoc,followed_success]
    congr 1
    funext piece
    congr 1
    funext longer
    exact round_trip longer (rest.drop piece.2)
termination_by remaining.length
decreasing_by simp; omega

theorem run_substitution (template : JSString) :
    run δ (StringFn.getSubstitution r matched s pos caps named template) =
      expand δ r matched s pos caps named JSString.empty template.val :=
  round_trip JSString.empty template.val

/-- Without named groups the complete expansion is a pure sequence of
code units. This definition makes no assumption that they fit a String. -/
def units (matched s : JSString) (pos : Nat) (caps : Captures) (remaining : Units) : Units :=
  match remaining with
  | [] => []
  | a :: rest =>
    let p := literal matched s pos caps a rest
    p.1 ++ units matched s pos caps (rest.drop p.2)
termination_by remaining.length
decreasing_by simp; omega

theorem plain (output : JSString) (remaining : Units) :
    expand δ r matched s pos caps none output remaining =
      concatenate (output.val ++ units matched s pos caps remaining) := by
  cases remaining with
  | nil => rw [expand,units,List.append_nil,concat_value]
  | cons a rest =>
    rw [expand,units]
    simp only [reference,followed_success]
    conv => rhs; rw [← List.append_assoc,← concat_pair]
    congr 1
    funext longer
    exact plain longer (rest.drop (literal matched s pos caps a rest).2)
termination_by remaining.length
decreasing_by simp; omega

theorem no_groups (template : JSString) :
    run δ (StringFn.getSubstitution r matched s pos caps none template) =
      concatenate (units matched s pos caps template.val) := by
  rw [run_substitution,plain]
  rfl

/-- The ! calls from replace and replaceAll can never throw. The
absence of a representable result is a distinct issue. -/
theorem never_throws {template : JSString} :
    Conventions.AlwaysNormal δ h (StringFn.getSubstitution r matched s pos caps none template) := by
  intro f e
  change ¬run δ _ h f (.error e)
  rw [no_groups]
  exact concat_error

theorem fits (template : JSString) :
    (∃ final answer, Runs δ h (StringFn.getSubstitution r matched s pos caps none template)
      final answer) ↔ (units matched s pos caps template.val).length < 2^53 := by
  simp only [← show ∀ p : Program JSString, ∀ f out, run δ p h f out = Runs δ h p f out from
    fun _ _ _ => rfl,no_groups]
  constructor
  · rintro ⟨_,_,_,text,eq,_⟩
    rw [←eq]
    exact text.property
  · intro bound
    exact ⟨h,_,rfl,⟨_,bound⟩,rfl,rfl⟩

end Ecma262.Runtime.SubstitutionAudit
