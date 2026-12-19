module

public import Ecma262.Runtime.ParameterAudit.Length

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrowAudit

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h final : Heap} {fn : ObjectId} {c : Cell}
  {slots : FunctionSlots} {out : Outcome Unit}

def named (c : Cell) (s : JSString) : Cell :=
  {c with base := c.base.put (key "name") ⟨.data (.string s) false,false,true⟩}

def nameUnits (h : Heap) : Key ⊕ PrivateName → Units
  | .inl (.str s) => s.val
  | .inr p => p.description.val
  | .inl (.sym k) =>
    match h.symbolDescriptions k with
    | none => []
    | some d => [91] ++ d.val ++ [93]

private def observed (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.string units,out => final = h ∧ ∃ s : JSString, s.val = units ∧ out = .ok s
  | _,.description k,out => final = h ∧ out = .ok (h.symbolDescriptions k)
  | _,.read obj,out => final = h ∧ ∃ cell, h.objects obj = some cell ∧ out = .ok cell
  | _,_,_ => True

private theorem observe {op : Command α} {answer : Outcome α} (step : Executes δ h op final answer) :
    observed h final op answer := by
  cases step <;> try exact True.intro
  case string => exact ⟨rfl,_,rfl,rfl⟩
  case description => exact ⟨rfl,rfl⟩
  case read => exact ⟨rfl,_,by assumption,rfl⟩

theorem function_name (name : Key ⊕ PrivateName) :
    Runs δ h (functionName name) final answer ↔
      final = h ∧ ∃ s : JSString, s.val = nameUnits h name ∧ answer = .ok s := by
  have immediate (s : JSString) :
      Runs δ h (.done s) final answer ↔
        final = h ∧ ∃ t : JSString, t.val = s.val ∧ answer = .ok t := by
    unfold Program.done; rw [ArrayInstances.done_iff]
    exact and_congr_right fun _ => ⟨fun eq => ⟨s,rfl,eq⟩,
      fun ⟨_,eq,a⟩ => by rw [a,Subtype.ext eq]⟩
  rcases name with (s|k)|p
  · exact immediate s
  · constructor
    · intro run
      cases run with
      | step read tail =>
        obtain ⟨same,rfl⟩ := observe read; subst_vars; rename_i heap
        dsimp only [nameUnits]
        cases e : heap.symbolDescriptions k <;> rw [e] at tail
        · exact (immediate JSString.empty).mp tail
        cases tail with
        | step join done => cases done; exact observe join
    · rintro ⟨rfl,⟨u,bound⟩,eq,rfl⟩
      refine .step .description ?_
      dsimp only [nameUnits] at eq
      cases e : final.symbolDescriptions k <;> rw [e] at eq
      · exact (immediate JSString.empty).mpr ⟨rfl,_,eq,rfl⟩
      change u = _ at eq
      subst u
      exact .step (.string bound) .done
  · exact immediate p.description

private def assign (fn : ObjectId) (s : JSString) : Program Unit :=
  definePropertyOrThrow fn (key "name")
    ⟨.data (some (.string s)) (some false),some false,some true⟩

private theorem assign_iff (live : h.objects fn = some c) (kind : c.flavor = .function slots)
    (ext : c.base.extensible = true) (fresh : c.base.own (key "name") = none) (s : JSString) :
    Runs (ecmaDispatch initial opts host policy) h (assign fn s) final out ↔
      final = h.set fn (named c s) ∧ out = .ok () := by
  let d : Descriptor := ⟨.data (some (.string s)) (some false),some false,some true⟩
  have action : (ecmaDispatch initial opts host policy).body h.contexts fn c
      (.defineOwn (key "name") d) = some (saveChange fn c (true,(named c s).base)) := by
    simp only [ecmaDispatch,kind,functionBody,ordinaryBody,Ordinary.defineOwnProperty,
      Descriptor.validate,ext,fresh]
    rfl
  constructor
  · intro run
    unfold assign definePropertyOrThrow checkSuccess at run
    obtain ⟨_,_,commit,check⟩ := Conventions.steps_iff.mp run
    obtain ⟨_,_,found,dispatch,update⟩ := Conventions.method_iff.mp commit
    rw [live] at found; cases found
    rw [action] at dispatch; cases dispatch
    obtain ⟨rfl,rfl⟩ := (ArrayInstances.save_iff live _).mp update
    cases check
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .step (.invoke live action ((ArrayInstances.save_iff live _).mpr ⟨rfl,rfl⟩)) .done

theorem set_name_iff (live : h.objects fn = some c) (kind : c.flavor = .function slots)
    (ext : c.base.extensible = true) (fresh : c.base.own (key "name") = none)
    (name : Key ⊕ PrivateName) :
    Runs (ecmaDispatch initial opts host policy) h (setFunctionName fn name) final out ↔
      ∃ s : JSString, s.val = nameUnits h name ∧ final = h.set fn (named c s) ∧ out = .ok () := by
  unfold setFunctionName
  constructor
  · intro run
    obtain ⟨_,_,start,next⟩ := Conventions.steps_iff.mp run
    obtain ⟨same,s,eq,rfl⟩ := (function_name name).mp start
    subst_vars
    cases next with
    | step get tail =>
      obtain ⟨same,_,found,rfl⟩ := observe get
      rw [live] at found
      cases found
      subst_vars
      dsimp only [Program.bind] at tail
      rw [kind] at tail
      exact ⟨s,eq,(assign_iff live kind ext fresh s).mp tail⟩
  · rintro ⟨s,eq,rfl,rfl⟩
    refine Conventions.steps_iff.mpr ⟨h,.ok s,(function_name name).mpr ⟨rfl,s,eq,rfl⟩,
      .step (.read live) ?_⟩
    dsimp only [Program.bind]
    rw [kind]
    exact (assign_iff live kind ext fresh s).mpr ⟨rfl,rfl⟩

theorem set_name (live : h.objects fn = some c) (kind : c.flavor = .function slots)
    (ext : c.base.extensible = true) (fresh : c.base.own (key "name") = none)
    (s : JSString) :
    Runs (ecmaDispatch initial opts host policy) h (setFunctionName fn (.inl (.str s))) final out ↔
      final = h.set fn (named c s) ∧ out = .ok () := by
  rw [set_name_iff live kind ext fresh]
  exact ⟨fun ⟨_,eq,p⟩ => by rw [← show _ = s from Subtype.ext eq]; exact p,
    fun p => ⟨s,rfl,p⟩⟩

end Ecma262.Runtime.ArrowAudit
