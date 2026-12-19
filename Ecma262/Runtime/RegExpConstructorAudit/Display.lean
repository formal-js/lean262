module

public import Ecma262.Runtime.RegExpConstructorAudit.Flags

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpConstructorAudit
open ReferenceRecords
open ArgumentAudit (expectObject run_object_required)
open RegExpReplaceAudit (readKey)
open SubstitutionAudit (rendered rendered_iff str)
open DateAudit (extract run_extract extracted)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {recv : Value}
  {h f : Heap} {out : Outcome Value} {c : Cell} {slots : RegExp.Slots}

/-- EscapeRegExpPattern is constrained both by its grammar and matcher
obligations and by prior choices for this source/flags pair. -/
def memo (h : Heap) (slots : RegExp.Slots) (text : JSString) :=
  {h with escapedPatterns := fun source flags =>
    if source = slots.source ∧ flags = slots.flags then some text
    else h.escapedPatterns source flags}

def escape (slots : RegExp.Slots) : Effect JSString :=
  fun h f out => ∃ t, RegExp.EscapePattern slots t ∧
    (∀ prior, h.escapedPatterns slots.source slots.flags = some prior → prior = t) ∧
    f = memo h slots t ∧ out = .ok t

private def escaped : {α : Type} → Command α → Effect α
  | _, .escapePattern slots => escape slots
  | _, _ => fun _ _ _ => True

private theorem choice {op : Command α} {answer : Outcome α}
    (cmd : Executes δ h op f answer) : escaped op h f answer := by
  cases cmd <;> try exact True.intro
  case escapePattern result same => exact ⟨_,result,same,rfl,rfl⟩

theorem run_escape :
    run δ (Program.issue (.escapePattern slots)) = escape slots := by
  funext h f out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd tail => cases tail; exact choice cmd
  · rintro ⟨_,result,same,rfl,rfl⟩
    exact .step (.escapePattern result same) .done

def source (r : Realm) (recv : Value) : Effect Value :=
  followed (expectObject recv) fun o =>
  followed (objectSlot o) fun cell =>
  if cell.regExp.isSome || cell.undefinedSlots.contains "OriginalSource" then
    followed (extract cell.regExp) fun reg =>
    followed (escape reg) fun text => success (.string text)
  else if o == r.regExpProto then success (.string (lit "(?:)")) else failure .typeError

theorem run_source : run δ (regExpSource r recv) = source r recv := by
  simp only [regExpSource,source,Bind.bind,pure,run_bind,run_object_required,run_read,
    run_if,run_extract,run_done,run_raise,run_escape]

theorem source_unbranded (found : h.objects obj = some c) (empty : c.regExp = none)
    (no : c.undefinedSlots.contains "OriginalSource" = false) :
    source r (.object obj) h =
      (if obj == r.regExpProto then success (.string (lit "(?:)")) else failure .typeError) h := by
  simp only [source,expectObject,followed_success,object_at found,empty,no]
  rfl

theorem source_saved (found : h.objects obj = some c) (saved : c.regExp = some slots) :
    source r (.object obj) h f out ↔
    ∃ t, RegExp.EscapePattern slots t ∧
      (∀ prior, h.escapedPatterns slots.source slots.flags = some prior → prior = t) ∧
      f = memo h slots t ∧ out = .ok (.string t) := by
  simp only [source,expectObject,followed_success,object_at found,saved,Option.isSome_some,
    Bool.true_or,ite_true,extracted,Option.some.injEq,exists_eq_left']
  constructor
  · rintro (⟨_,_,⟨_,ok,same,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,_,eq⟩,_⟩)
    · cases eq; exact ⟨_,ok,same,rfl,rfl⟩
    · contradiction
  · rintro ⟨_,ok,same,rfl,rfl⟩
    exact .inl ⟨_,_,⟨_,ok,same,rfl,rfl⟩,rfl,rfl⟩

theorem source_repeat {prior : JSString}
    (found : h.objects obj = some c) (saved : c.regExp = some slots)
    (seen : h.escapedPatterns slots.source slots.flags = some prior)
    (got : source r (.object obj) h f out) :
    out = .ok (.string prior) ∧ f = h := by
  obtain ⟨t,_,same,rfl,rfl⟩ := (source_saved found saved).mp got
  cases same prior seen
  refine ⟨rfl,?_⟩
  have eq : (memo h slots prior).escapedPatterns = h.escapedPatterns := by
    funext a b
    simp only [memo]
    split
    · rename_i same
      rw [same.1,same.2,seen]
    · rfl
  exact congrArg (fun value => {h with escapedPatterns := value}) eq

def display (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  followed (expectObject recv) fun o =>
  followed (readKey δ o (key "source")) fun first =>
  followed (str δ r first) fun pattern =>
  followed (readKey δ o (key "flags")) fun second =>
  followed (str δ r second) fun mods =>
  rendered ([47] ++ pattern.val ++ [47] ++ mods.val)

theorem run_display : run δ (regExpToString r recv) = display δ r recv := by
  simp only [regExpToString,display,readKey,Runtime.get,str,rendered,Bind.bind,pure,
    run_bind,run_object_required,run_invoke,OperatorsAudit.run_coercion,TemplateAudit.joined,run_done]

/-- Coercion of source occurs before even looking up flags. -/
theorem display_source_throw {mid : Heap} {v : Value} {err : Abrupt}
    (read : readKey δ obj (key "source") h mid (.ok v))
    (bad : str δ r v mid f (.error err)) :
    display δ r (.object obj) h f (.error err) :=
  .inl ⟨_,obj,⟨rfl,rfl⟩,.inl ⟨_,_,read,.inr ⟨_,bad,rfl⟩⟩⟩

end Ecma262.Runtime.RegExpConstructorAudit
