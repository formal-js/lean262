module

public import Ecma262.RegExp.Reader.Escape.LeafAliases

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Property.Data
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {s p v val : List Nat} {m : Mode} {e : Property.Expression}

private theorem named (matched : unicodeMatchPropertyValue p v = some val) :
    (Property.namedCharacters p val).isSome = true := by
  unfold unicodeMatchPropertyValue at matched
  unfold Property.namedCharacters
  split at matched
  · rename_i h;rw [ite_eq_left h];exact category_alias matched
  rename_i no
  rw [ite_eq_right no]
  split at matched
  · rename_i either
    obtain ⟨sc,scx⟩ := script_alias matched
    split
    · exact sc
    rename_i other
    rw [ite_eq_left ((Bool.or_eq_true_iff.mp either).resolve_left other)]
    exact scx
  contradiction

private theorem binary_resolve (has : (binaryAlias s).isSome)
    (found : unicodeMatchProperty m s = some p) : (binary p).isSome = true := by
  obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨yes,no,no'⟩ := binary_alias hit
  unfold unicodeMatchProperty at found
  rw [no,no',hit] at found
  split at found <;> cases found <;> exact yes

private theorem strings_resolve (has : propertyMayContainStrings s = true)
    (found : unicodeMatchProperty m s = some p) :
    m = .unicodeSets ∧ (emoji p).isSome = true := by
  obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨yes,no,no',_⟩ := string_alias hit
  unfold unicodeMatchProperty at found
  rw [no,no',hit] at found
  split at found
  · rename_i eq; cases found; exact ⟨eq_of_beq eq,yes⟩
  contradiction

theorem compile_property (parsed : Property.parse m s = some e) (ic : Bool) :
    (Property.compile m ic e).isSome = true := by
  unfold Property.parse at parsed
  simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at parsed
  obtain ⟨_,_,h⟩ := parsed
  split at h
  · split at h
    · rename_i v h'
      cases h
      change (category v |>.bind fun fn =>
        some (Property.characters m fn)).isSome = true
      exact Leaf.bind (category_alias h') (fun _ => rfl)
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨p,found,h⟩ := h
    split at h
    · rename_i check
      cases h
      obtain ⟨rfl,yes⟩ := strings_resolve check found
      obtain ⟨fn,ok⟩ := Option.isSome_iff_exists.mp yes
      simp [Property.compile,ok,Property.strings]
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨_,on,h⟩ := h
    cases h
    split at on <;> try contradiction
    rename_i yes
    obtain ⟨fn,ok⟩ := Option.isSome_iff_exists.mp (binary_resolve yes found)
    simp [Property.compile,ok]
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨p,_,v,matched,rfl⟩ := h
  obtain ⟨fn,ok⟩ := Option.isSome_iff_exists.mp (named matched)
  simp [Property.compile,ok]



theorem property_defined (h : (Property.parse m s).isSome = true) (ic negative : Bool)
    (legal : negative = true → propertyMayContainStrings s = false) :
    (propertyEscape m ic negative s).isSome = true := by
  obtain ⟨expr,parsed⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨set,computed⟩ := Option.isSome_iff_exists.mp (compile_property parsed ic)
  cases negative
  · simp [propertyEscape,parsed,computed]
  simp [propertyEscape,parsed,computed,legal rfl]

open Respell Respell.Mixed UnicodeRewrite
variable {ρ : Env} {c : Config} {r : Rule} {part rest : Grammar.Stream} {k : Context}

theorem may_strings (mem : r ∈ productions c .UnicodePropertyValueExpression)
    (d : Chart.D c ρ r.rhs (part ++ rest) rest) :
    mayContainStrings (.production .UnicodePropertyValueExpression part ρ d.forest) =
      propertyMayContainStrings (Grammar.spelling part) := by
  have span := List.append_cancel_right d.forest_span
  generalize part ++ rest = start at d
  change _ ∈ rulesUnicodePropertyValueExpression at mem
  rcases List.mem_cons.mp mem with rfl|last
  · cases d with
    | call _ _ _ _ next =>
      cases next with
      | chars read tail =>
        cases tail with
        | call _ _ _ _ last =>
          cases last
          have middle : 61 ∈ Grammar.spelling part := by
            rw [← span]
            simp only [Derivation.forest,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,
              sp,AnnexAudit.Priority.spelled,read]
            exact List.mem_append_right _ (.head _)
          symm
          apply Bool.eq_false_iff.mpr
          intro h
          obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp h
          exact (string_alias eq).2.2.2 middle
  cases List.mem_singleton.mp last
  cases d with
  | call _ _ _ _ last => cases last;rfl

abbrev mode (k : Context) := if k.sets then Mode.unicodeSets else Mode.unicode

theorem property_total {root : Node} {n : Nat}
    (mem : r ∈ productions c .CharacterClassEscape)
    (d : Chart.D c ρ r.rhs (part ++ rest) rest)
    (valid : checks k root n (.production .CharacterClassEscape part ρ d.forest) = true)
    (ic : Bool) : (compileToCharSet (mode k) ic
      (.production .CharacterClassEscape part ρ d.forest) k.annex).isSome = true := by
  have span := List.append_cancel_right d.forest_span
  obtain ⟨ok,below⟩ := checks_iff.mp valid
  generalize part ++ rest = start at d
  change _ ∈ rulesCharacterClassEscape at mem
  simp only [rulesCharacterClassEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases d with
    | chars h next =>
      cases next
      all_goals first
      | (simp only [Derivation.forest,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
         subst part
         change (((Grammar.spelling _).head?).bind (basicClassEscape (mode k) ic)).isSome = true
         rw [Node.span,AnnexAudit.Priority.spelled,h]
         rfl)
      | (rename_i inner _ _ signs _ text endTok; cases endTok)
      all_goals
        rename_i text last;cases last
        have parsed := (checks_iff.mp (below _ (.tail _ (.head _)))).1
        change (propertyEscape (mode k) ic ((Grammar.spelling part).head? == some 80)
          (Grammar.spelling _)).isSome = true
        simp only [Derivation.forest,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
        rw [← span,sp,AnnexAudit.Priority.spelled,h]
        apply property_defined parsed
        intro negative
        first
        | contradiction
        | simp only [Derivation.forest,validPatternNode,Node.text,Node.span,AnnexAudit.Priority.spelled,h] at ok
          change propertyMayContainStrings (Grammar.spelling inner) = false
          simpa [may_strings signs text] using ok

end Ecma262.RegExp.Reader.Leaf
