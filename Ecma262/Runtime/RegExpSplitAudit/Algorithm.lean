module

public import Ecma262.Runtime.RegExpSplitAudit.Search
public import Ecma262.Runtime.PromiseAudit.Species
public import Ecma262.Runtime.ArrayPublic.Species
public import Ecma262.Runtime.StringAudit.Order

@[expose] public section

namespace Ecma262.Runtime.RegExpSplitAudit
open ReferenceRecords OperatorsAudit RegExpReplaceAudit
open SubstitutionAudit (str)
open TemplateAudit (concatenate joined)
open RegExpSymbolFn (fullUnicode sticky)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {obj splitter a : ObjectId} {s flags : JSString}
    {unicode : Bool} {limit : Nat} {h z : Heap} {out : Outcome Value}
    {recv arg bound : Value}

/-- Sticky construction checks for a literal y, independently of u/v.
In particular this is not a test of the original object's [[RegExpMatcher]]. -/
def newFlags (f : JSString) : Effect JSString :=
  if 121 ∈ f.val then success f else concatenate (f.val ++ [121])

theorem run_sticky : run δ (sticky flags) = newFlags flags := by
  simp only [sticky,newFlags,List.contains_iff_mem,run_if,pure,run_done,joined]

theorem flags_ok {fresh : JSString} :
    newFlags flags h z (.ok fresh) ↔ z = h ∧
      fresh.val = if 121 ∈ flags.val then flags.val else flags.val ++ [121] := by
  unfold newFlags
  split
  · simp only [success,Except.ok.injEq,Subtype.ext_iff]
  · exact SubstitutionAudit.concat_ok

/-- A custom getter may produce a maximum-length string without y. The
specified concatenation has no String value, and no exception is given. -/
theorem flags_overflow :
    (¬ ∃ f out, newFlags flags h f out) ↔ 121 ∉ flags.val ∧ flags.val.length = 2^53-1 := by
  constructor
  · intro bad
    have missing : 121 ∉ flags.val := by
      intro yes
      exact bad ⟨h,.ok flags,flags_ok.mpr ⟨rfl,by rw [ite_eq_left yes]⟩⟩
    refine ⟨missing,?_⟩
    have := flags.property
    apply Classical.byContradiction
    intro neq
    have safe : (flags.val ++ [121]).length < 2^53 := by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    exact bad ⟨h,.ok ⟨_,safe⟩,flags_ok.mpr ⟨rfl,by rw [ite_eq_right missing]⟩⟩
  · rintro ⟨missing,maximal⟩ ⟨f,out,ran⟩
    rw [newFlags,ite_eq_right missing] at ran
    obtain ⟨_,fresh,eq,_⟩ := ran
    have size := fresh.property
    rw [eq,List.length_append,List.length_cons,List.length_nil] at size
    omega

def atLimit (δ : Dispatch) (r : Realm) (splitter a : ObjectId) (s : JSString)
    (unicode : Bool) (limit : Nat) : Effect Value :=
  if limit = 0 then success (.object a)
  else if s.val.isEmpty then
    followed (execute δ r splitter s) fun m =>
      if m.isNone then
        followed (ArrayMoves.update δ a (.defineOwn (key "0") (dataDescriptor (.string s))))
          fun _ => success (.object a)
      else success (.object a)
  else followed (Loop (step δ r splitter a s unicode limit) {}) fun _ => success (.object a)

/-- Receiver check and input conversion precede species lookup. The
new matcher and array both exist before the first limit conversion. -/
def algorithm (δ : Dispatch) (r : Realm) (recv arg bound : Value) : Effect Value :=
  match recv with
  | .object obj =>
    followed (str δ r arg) fun s =>
    followed (PromiseAudit.species δ r obj r.regExpConstructor) fun ctor =>
    followed (readFlags δ r obj) fun f =>
    followed (newFlags f) fun fresh =>
    followed (method δ ctor (.construct [recv,.string fresh] ctor)) fun splitter =>
    followed (allocate (ArrayInstances.initial r 0)) fun a =>
    followed (StringAudit.splitLimit δ r bound) fun limit =>
      atLimit δ r splitter a s (fullUnicode f) limit
  | _ => ReferenceRecords.failure .typeError

theorem run_split :
    run δ (regExpSplit r recv arg bound) = algorithm δ r recv arg bound := by
  cases recv <;> simp only [regExpSplit,requireObject,algorithm,Bind.bind,pure,run_bind,
    run_raise,followed_failure,run_done,followed_success,run_flags,
    RegExpSymbolFn.string,run_coercion,str,PromiseAudit.run_species,run_sticky,
    construct,Option.getD,run_invoke,ArrayPublic.Species.run_ordinary,ArrayPublic.Species.ordinary,
    show ¬ (0 > (2^32-1 : Nat)) by decide,ite_false,StringAudit.splitLimit,run_if,
    atLimit,run_execute,run_search,createDataPropertyOrThrow,createDataProperty,
    ArrayMoves.check_eq]
  by_cases missing : bound = .undefined <;>
    simp only [missing,ite_true,ite_false,followed_assoc,followed_success]

theorem method_split :
    run δ (regExpMethod r .split recv arg bound) = algorithm δ r recv arg bound := run_split

end Ecma262.Runtime.RegExpSplitAudit
