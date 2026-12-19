module

public import Ecma262.Grammar.TokenAudit.Words

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! §13.1 Identifiers. Separate raw terminal recognition from the
context-sensitive early errors applied to the decoded code points. -/

namespace Ecma262.Grammar.TokenAudit

open Notation IdentifierNames
variable {c : Config} {k : NT} {ρ : Env} {ts : Stream} {children : List Node} {t : Token}
  {strict moduleGoal json : Bool} {ps : Source}

def roles : List NT := [.IdentifierReference,.BindingIdentifier,.LabelIdentifier]

def yieldWord : List Nat := [121,105,101,108,100]
def awaitWord : List Nat := [97,119,97,105,116]
def bindingWords : List (List Nat) := [[97,114,103,117,109,101,110,116,115],[101,118,97,108]]

def Permitted (k : NT) (ρ : Env) (strict moduleGoal : Bool) (word : List Nat) : Prop :=
  (word = yieldWord → strict = false ∧ ρ .Yield = false) ∧
  (word = awaitWord → moduleGoal = false ∧ ρ .Await = false) ∧
  (strict = true → word ∉ strictReserved) ∧
  (strict = true → k = .BindingIdentifier → word ∉ bindingWords) ∧
  (word ∈ ReservedWord → word = yieldWord ∨ word = awaitWord)

theorem valid_iff (decoded : identifierCodePoints (.production k ts ρ children) = some ps) :
    validIdentifier strict moduleGoal (.production k ts ρ children) = true ↔
      Permitted k ρ strict moduleGoal (ps.map Fin.val) := by
  simp only [validIdentifier,decoded,Id.run]
  simp [Permitted,yieldWord,awaitWord,bindingWords,pure]
  grind only


theorem primary (role : k ∈ roles) (decoded : identifierCodePoints (.production k ts ρ children) = some ps) :
    ExpressionErrors.checkPrimary strict moduleGoal json (.production k ts ρ children) = .ok () ↔
      Permitted k ρ strict moduleGoal (ps.map Fin.val) ∧
      (ps.flatMap UTF16.encode).length < 2^53 := by
  rw [← valid_iff decoded]
  simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
  rcases role with rfl|rfl|rfl <;>
    simp [ExpressionErrors.checkPrimary,identifierStringValue,decoded,fromUnits] <;>
    split
  all_goals
    first
    | simp_all only [Bool.not_eq_true] <;> exact ⟨fun e => by contradiction,fun h => by simp_all⟩
    | simp_all <;> split <;> simp_all <;> first | rfl | intro; contradiction

theorem grammar (role : k ∈ roles) (args : List Argument)
    (sub : Parse c .IdentifierName [] (input t.text)) (raw : t.text.map Fin.val ∉ ReservedWord) :
    ∃ d : Parse c k args [t], root d =
      .production k [t] (bindArgs c (fun _ => false) args)
        [.production .Identifier [t] (fun _ => false) [.token .IdentifierName t [root sub]]] := by
  have row : branch .Identifier ∈ productions c k := by
    simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
    rcases role with rfl|rfl|rfl <;> exact .head _
  have guard : Condition.holds c (spelling [t]) (.exclude ReservedWord) = true := by
    simp [Condition.holds,spelling,raw]
  have forest : sub.forest = [root sub] := by
    generalize eq : input t.text = xs at sub
    cases sub with
    | call _ _ _ _ next =>
      cases next
      simp only [root,List.append_nil]
      rfl
  refine ⟨.call (part := [t]) (ts := []) row (by simp [branch])
    (.call (part := [t]) (ts := []) (r := ⟨[],[.token .IdentifierName []],.exclude ReservedWord⟩)
      (.head _) (by simp) (.token sub .done) guard .done) rfl .done,?_⟩
  rw [← forest]
  rfl


private theorem wrapper (role : k ∈ roles) (x : Node) :
    identifierCodePoints (.production k [t] ρ
      [.production .Identifier [t] (fun _ => false) [.token .IdentifierName t [x]]]) =
    identifierCodePoints x := by
  simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
  rcases role with rfl|rfl|rfl
  all_goals
    change (do return (← [show Option Source from
        (do return (← [identifierCodePoints (.token .IdentifierName t [x])].mapM id).flatten)].mapM id).flatten :
      Option Source) = _
    rw [token_points]
    cases identifierCodePoints x <;> simp

/-- An escaped name always takes the Identifier alternative. The actual
primary early error check uses decoded characters, even for an escape that
spells a reserved word or a code point disallowed at its position. -/
theorem escaped (role : k ∈ roles) (args : List Argument)
    (sub : Parse c .IdentifierName [] (input t.text)) (esc : 92 ∈ t.text.map Fin.val)
    (meaning : Decodes c (root sub) ps) :
    ∃ d : Parse c k args [t], ∀ strict moduleGoal json,
      ExpressionErrors.checkPrimary strict moduleGoal json (root d) = .ok () ↔
      Allowed ps ∧ Permitted k (bindArgs c (fun _ => false) args) strict moduleGoal (ps.map Fin.val) ∧
        (ps.flatMap UTF16.encode).length < 2^53 := by
  obtain ⟨d,shape⟩ := grammar role args sub
    (fun m => escaped_not_reserved (c := c) esc (reserved_iff.mpr m))
  refine ⟨d,?_⟩
  intro strict moduleGoal json
  rw [shape]
  by_cases ok : Allowed ps
  · rw [and_iff_right ok]
    exact primary role ((wrapper role _).trans ((meaning.result _).mpr ⟨rfl,ok⟩))
  · have bad := meaning.error.mpr ok
    have bad' := (wrapper (t := t) (ρ := bindArgs c (fun _ => false) args) role _).trans bad
    rw [iff_false_intro ok,false_and,iff_false]
    simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
    rcases role with rfl|rfl|rfl
    all_goals
      simp only [ExpressionErrors.checkPrimary,validIdentifier,bad']
      intro h
      contradiction

def contextual (k : NT) (p : Param) (word : List Nat) : Rule :=
  ⟨if k = .BindingIdentifier then [] else [(p,false)],[.word word],.always⟩

/-- Grammar stage, before early errors. Both contextual words parse
as bindings even when the parameters are set, as required for ASI. -/
theorem role_iff (role : k ∈ roles) {args : List Argument} {rest : Stream} :
    Derives c ρ [.call k args] (t :: rest) rest ↔
      (lexical c .IdentifierName t.text [] ∧ t.text.map Fin.val ∉ ReservedWord) ∨
      ((k = .BindingIdentifier ∨ bindArgs c ρ args .Yield = false) ∧ t.text.map Fin.val = yieldWord) ∨
      ((k = .BindingIdentifier ∨ bindArgs c ρ args .Await = false) ∧ t.text.map Fin.val = awaitWord) := by
  have table : productions c k = [branch .Identifier, contextual k .Yield yieldWord,
      contextual k .Await awaitWord] := by
    simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
    rcases role with rfl|rfl|rfl <;> rfl
  rw [show t :: rest = [t] ++ rest from rfl,row_iff,table]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
  simp only [enabled_iff (c := c),branch,contextual,Condition.holds,List.cons_append,List.nil_append,
    whole_token,identifier_iff]
  by_cases bind : k = .BindingIdentifier <;> simp [bind]
  grind only


private theorem terminal (role : k ∈ roles) :
    identifierCodePoints (.production k [t] ρ [.terminal [t]]) = some t.text := by
  suffices ∀ xs : Source, (xs.map Fin.val).mapM asPoint = some xs by
    simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
    rcases role with rfl|rfl|rfl <;>
      change (spelling [t]).mapM asPoint = some t.text <;>
      simpa [spelling] using this t.text
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : asPoint x.val = some x := dite_eq_left x.isLt
    simp [eq,ih]

/-- Direct literal productions for the two reserved contextual words.
This preserves their early errors even in BindingIdentifier, where both
parameter settings are syntactically enabled. -/
theorem direct (role : k ∈ roles) {args : List Argument} {p : Param}
    (spell : (p = .Yield ∧ t.text.map Fin.val = yieldWord) ∨
      (p = .Await ∧ t.text.map Fin.val = awaitWord))
    (enabled : k = .BindingIdentifier ∨ bindArgs c (fun _ => false) args p = false) :
    ∃ d : Parse c k args [t], ∀ strict moduleGoal json,
      ExpressionErrors.checkPrimary strict moduleGoal json (root d) = .ok () ↔
      bindArgs c (fun _ => false) args p = false ∧
        (p = .Yield → strict = false) ∧ (p = .Await → moduleGoal = false) := by
  have row : contextual k p (t.text.map Fin.val) ∈ productions c k := by
    simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
    rcases spell with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rw [h] <;>
      rcases role with rfl|rfl|rfl <;> first | exact .tail _ (.head _) | exact .tail _ (.tail _ (.head _))
  have guard : ∀ q b, (q,b) ∈ (contextual k p (t.text.map Fin.val)).conditions →
      bindArgs c (fun _ => false) args q = b := by
    rcases enabled with rfl|ok
    · simp [contextual]
    · by_cases b : k = .BindingIdentifier <;> simp [contextual,b,ok]
  refine ⟨.call (part := [t]) (ts := []) row guard (.word rfl .done) rfl .done,?_⟩
  intro strict moduleGoal json
  change ExpressionErrors.checkPrimary strict moduleGoal json
    (.production k [t] (bindArgs c (fun _ => false) args) [.terminal [t]]) = .ok () ↔ _
  rw [primary role (terminal role)]
  rcases spell with ⟨rfl,h⟩|⟨rfl,h⟩
  · have e : t.text = [121,105,101,108,100] := (List.map_inj_right (fun _ _ x => Fin.ext x)).mp h
    rw [h,e]
    have ok : (List.flatMap UTF16.encode ([121,105,101,108,100] : Source)).length < 2^53 := by decide
    have b : yieldWord ∉ bindingWords := by decide
    have n : yieldWord ≠ awaitWord := by decide
    rw [and_iff_left ok]
    simp [Permitted,b,n]
    grind only
  · have e : t.text = [97,119,97,105,116] := (List.map_inj_right (fun _ _ x => Fin.ext x)).mp h
    rw [h,e]
    have ok : (List.flatMap UTF16.encode ([97,119,97,105,116] : Source)).length < 2^53 := by decide
    have b : awaitWord ∉ bindingWords := by decide
    have n : awaitWord ≠ yieldWord := by decide
    have a : awaitWord ∉ strictReserved := by decide
    rw [and_iff_left ok]
    simp [Permitted,b,n,a]
    grind only

theorem prohibited (role : k ∈ roles)
    (word : t.text.map Fin.val ∈ ReservedWord)
    (notYield : t.text.map Fin.val ≠ yieldWord)
    (notAwait : t.text.map Fin.val ≠ awaitWord) {args : List Argument} {rest : Stream} :
    ¬Derives c ρ [.call k args] (t :: rest) rest := by
  rw [role_iff role]
  simp [word,notYield,notAwait]

end Ecma262.Grammar.TokenAudit
