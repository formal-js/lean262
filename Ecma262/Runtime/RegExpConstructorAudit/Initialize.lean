module

public import Ecma262.Runtime.GlobalAudit.Operations
public import Ecma262.Runtime.RegExpInstances
public import Ecma262.Runtime.RegExpReplaceAudit.Match
public import Ecma262.Runtime.ArrayPublic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpConstructorAudit
open ReferenceRecords
open RegExpInstances (blank allocated afterAlloc OrdinaryMethods install Parsed)
open RegExpReplaceAudit (readKey writeIndex run_set)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {nt obj : ObjectId} {pattern flags : Value}
  {source mods : JSString}

/-- An object-valued prototype is used directly, even across realms. The
fallback consults the *new target's* realm, which can itself throw. -/
def prototype (δ : Dispatch) (r : Realm) (nt : ObjectId) : Effect ObjectId :=
  followed (readKey δ nt (key "prototype")) fun
    | .object p => success p
    | _ => followed (run δ (getFunctionRealm r nt)) fun realm => success realm.regExpProto

theorem run_prototype :
    run δ (getPrototypeFromConstructor r nt Realm.regExpProto) = prototype δ r nt := by
  simp only [getPrototypeFromConstructor,Runtime.get,prototype,readKey,Bind.bind,pure,run_bind,
    run_invoke]
  apply congrArg (followed _)
  funext v
  cases v <;> simp only [run_bind,run_done]

def reserve (δ : Dispatch) (r : Realm) (nt : ObjectId) : Effect ObjectId :=
  followed (prototype δ r nt) fun p =>
    fun h final out => ∃ fresh, h.objects fresh = none ∧
      final = afterAlloc h fresh p ∧ out = .ok fresh

private theorem setup (ordinary : OrdinaryMethods δ) (p : ObjectId) :
    run δ (do
      let o ← alloc (blank p)
      definePropertyOrThrow o (key "lastIndex") ⟨.data none (some true),some false,some false⟩
      return o) =
    fun h final out => ∃ fresh, h.objects fresh = none ∧
      final = afterAlloc h fresh p ∧ out = .ok fresh := by
  simp only [Bind.bind,pure,run_bind,run_alloc,GlobalAudit.run_define,GlobalAudit.define,run_done,
    CallAudit.followed_assoc]
  funext h final out
  apply propext
  constructor
  · rintro (⟨_,id,⟨_,fresh,rfl,eq⟩,rest⟩ | ⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq
      have live : (h.set id (blank p)).objects id = some (blank p) := by simp [Heap.set]
      have route := ordinary (h.set id (blank p)).contexts id (blank p)
        (.defineOwn (key "lastIndex") ⟨.data none (some true),some false,some false⟩) rfl rfl
      have exact : ∀ f result, method δ id
          (.defineOwn (key "lastIndex") ⟨.data none (some true),some false,some false⟩)
          (h.set id (blank p)) f result → f = afterAlloc h id p ∧ result = .ok true := by
        rintro f result ⟨cell,body,seen,ran,action⟩
        rw [live] at seen
        cases seen
        rw [route] at ran
        cases ran
        change Runs _ _ (Program.bind (write id (allocated p)) (fun _ => .done true)) _ _ at action
        change run _ _ _ _ _ at action
        rw [run_bind,run_write,run_done] at action
        rcases action with ⟨_,_,⟨_,rfl,_⟩,rfl,rfl⟩|⟨_,⟨_,_,eq⟩,_⟩
        · exact ⟨rfl,rfl⟩
        · contradiction
      rcases rest with ⟨_,_,performed,finish⟩|⟨_,performed,_⟩
      · obtain ⟨rfl,eq⟩ := exact _ _ performed
        cases eq
        simp only [ite_true,followed_success] at finish
        exact ⟨_,fresh,finish⟩
      · cases (exact _ _ performed).2
    · contradiction
  · rintro ⟨o,fresh,rfl,rfl⟩
    have live : (h.set o (blank p)).objects o = some (blank p) := by simp [Heap.set]
    have route := ordinary (h.set o (blank p)).contexts o (blank p)
      (.defineOwn (key "lastIndex") ⟨.data none (some true),some false,some false⟩) rfl rfl
    exact .inl ⟨_,o,⟨o,fresh,rfl,rfl⟩,.inl ⟨_,true,⟨_,_,live,route,
      .step (.write live) .done⟩,.inl ⟨_,(),⟨rfl,rfl⟩,rfl,rfl⟩⟩⟩

theorem run_allocated (ordinary : OrdinaryMethods δ) :
    run δ (regExpAlloc r nt) = reserve δ r nt := by
  simp only [regExpAlloc,ordinaryCreateFromConstructor,ordinaryObjectCreateWithSlots,
    Bind.bind,run_bind,run_prototype,CallAudit.followed_assoc,reserve]
  apply congrArg (followed _)
  funext p
  simpa only [Bind.bind,run_bind,CallAudit.followed_assoc,RegExpInstances.blank] using setup ordinary p


def parse (browser : Bool) (src flags : JSString) : Effect (Option Grammar.Node) :=
  fun h f out => ∃ tree, RegExp.ParsePattern browser
    (RegExp.text src (RegExp.hasEitherUnicodeFlag (RegExp.modeOf flags)))
    (flags.val.contains 117) (flags.val.contains 118) tree ∧ f = h ∧ out = .ok tree

private def parsed : {α : Type} → Command α → Effect α
  | _, .parsePattern browser src flags => parse browser src flags
  | _, _ => fun _ _ _ => True

private theorem parse_result {h f : Heap} {op : Command α} {out : Outcome α}
    (cmd : Executes δ h op f out) : parsed op h f out := by
  cases cmd <;> try exact True.intro
  case parsePattern result => exact ⟨_,result,rfl,rfl⟩

theorem run_parse {browser : Bool} :
    run δ (Program.issue (.parsePattern browser source mods)) = parse browser source mods := by
  funext h f out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd tail => cases tail; exact parse_result cmd
  · rintro ⟨_,result,rfl,rfl⟩
    exact .step (.parsePattern result) .done

def convert (δ : Dispatch) (r : Realm) : Value → Effect JSString
  | .undefined => success JSString.empty
  | v => SubstitutionAudit.str δ r v

theorem run_convert (v : Value) :
    run δ (patternString r v) = convert δ r v := by
  cases v <;> first | exact run_done _ | exact OperatorsAudit.run_coercion _

/-- Parse only after both observable conversions. Install into the current cell,
then attempt the strict write. In particular a failed set cannot roll back the
four slots installed immediately before the write. -/
def initialise (δ : Dispatch) (r : Realm) (obj : ObjectId)
    (pattern flags : Value) : Effect ObjectId :=
  followed (convert δ r pattern) fun src =>
  followed (convert δ r flags) fun mods =>
  if RegExp.validFlags mods then
    followed (parse r.browser src mods) fun
    | none => failure .syntaxError
    | some tree =>
      followed (objectSlot obj) fun c =>
      followed (writeSlot obj (install c r src mods tree)) fun _ =>
      followed (writeIndex δ obj (Number.ofInt 0)) fun _ => success obj
  else failure .syntaxError

theorem run_initialise :
    run δ (regExpInitialize r obj pattern flags) = initialise δ r obj pattern flags := by
  simp only [regExpInitialize,initialise,Bind.bind,run_bind,run_convert]
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext mods
  cases RegExp.validFlags mods
  · exact run_raise _
  · simp only [ite_true,run_bind,run_parse]
    apply congrArg (followed _)
    funext t
    cases t
    · exact run_raise _
    · simp only [pure,run_bind,run_read,run_write,run_set,run_done]
      rfl

end Ecma262.Runtime.RegExpConstructorAudit
