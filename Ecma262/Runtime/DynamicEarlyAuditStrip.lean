module

public import Ecma262.Runtime.DynamicEarlyAuditShape
public import Ecma262.Grammar.Notation.Terminals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Config} {k : DynamicKind} {t seen : Token} {role parent : SemicolonRole} {gap : Bool}
    {kind : Option NT} {pre rest out : Grammar.Stream} {xs : List Node}
    {args : List Argument} {ρ : Env}

namespace Strip

variable {row : List Atom} {w left : Token} {text : List Nat}

theorem word (hit : ReachesWith c t rest seen ρ parent (.word text :: row)
    (w :: pre) role gap kind) :
    w.text.map Fin.val = text ∧ ReachesWith c t rest seen ρ parent row pre role gap kind := by
  generalize e : w :: pre = prefixTokens at hit
  cases hit with
  | @prior _ _ part suffix _ _ _ _ _ past after =>
    obtain ⟨x,eq,ok⟩ := Notation.word_iff.mp past
    have single : part = [x] := List.append_cancel_right (bs := suffix ++ seen :: rest) eq
    subst part
    cases e
    exact ⟨ok,after⟩
  | word => contradiction

theorem noLT (hit : ReachesWith c t rest seen ρ parent (.noLT :: row) (w :: pre) role gap kind) :
    ReachesWith c t rest seen ρ parent row (w :: pre) role gap kind := by
  generalize e : w :: pre = prefixTokens at hit
  cases hit with
  | @prior _ _ part suffix _ _ _ _ _ past after =>
    have empty : part = [] := by
      have same {a b : Grammar.Stream} (d : Derives c ρ [.noLT] a b) : a = b := by
        obtain ⟨p⟩ := d
        cases p with | noLT _ done => cases done; rfl
      exact List.append_cancel_right (bs := suffix ++ seen :: rest) (same past)
    subst part
    cases e
    exact after
  | restricted => contradiction

/-- No token can be reached *after* consuming a nonempty prefix of
BindingIdentifier. IdentifierName is a single syntactic token regardless
of how many code points its lexical spelling contains. -/
private theorem binding_here
    (hit : ReachesWith c t rest seen ρ parent [.call .BindingIdentifier args] pre role gap kind) :
    pre = [] := by
  cases hit with
  | prior _ after => cases after
  | @call _ r _ _ _ _ _ _ _ _ mem _ _ sub =>
    change r ∈ rulesBindingIdentifier at mem
    simp only [rulesBindingIdentifier,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · cases sub with
      | prior _ after => cases after
      | call mem _ _ child =>
        cases List.mem_singleton.mp mem
        cases child with
        | token => rfl
        | prior _ after => cases after
    all_goals
      cases sub with
      | word => rfl
      | prior _ after => cases after

private theorem name_length (d : Derives c ρ [.opt (.call .BindingIdentifier args)] out rest) :
    out = rest ∨ ∃ w, out = w :: rest ∧ ForSites.Name w := by
  obtain ⟨d⟩ := d
  cases d with
  | skip last => cases last;exact .inl rfl
  | take bound =>
    cases bound with
    | call mem on sub ok last =>
      cases last
      obtain ⟨w,rfl,name⟩ := ForSites.name ⟨_,mem,on,ok,sub,rfl⟩
      exact .inr ⟨w,rfl,name⟩

private theorem not_left (name : ForSites.Name w) (text : w.text.map Fin.val = [40]) : False := by
  rw [ForSites.Name,Chains.spellingOf,text] at name
  contradiction

private theorem through_name {names : Grammar.Stream}
    (shape : names = [] ∨ ∃ w, names = [w] ∧ ForSites.Name w)
    (openParen : left.text.map Fin.val = [40])
    (hit : ReachesWith c t rest seen ρ parent (.opt (.call .BindingIdentifier args) :: .word [40] :: row)
      (names ++ left :: pre) role gap kind) :
    ReachesWith c t rest seen ρ parent row pre role gap kind := by
  generalize e : names ++ left :: pre = prefixTokens at hit
  cases hit with
  | take sub =>
    rw [binding_here sub] at e
    simp at e
  | @prior _ _ part suffix _ _ _ _ _ past after =>
    rcases name_length past with none|⟨x,eq,good⟩
    · have empty : part = [] := List.append_cancel_right (bs := suffix ++ seen :: rest) none
      subst part
      rcases shape with rfl|⟨w,rfl,name⟩ <;> cases e
      · exact (word after).2
      exact False.elim (not_left name (word after).1)
    · have single : part = [x] := List.append_cancel_right (bs := suffix ++ seen :: rest) eq
      subst part
      rcases shape with rfl|⟨w,rfl,name⟩ <;> cases e
      · exact False.elim (not_left good openParen)
      exact (word after).2

private def inside (k : DynamicKind) : List Atom :=
  [.call .FormalParameters k.parameterFlags,.word [41],.word [123],
    .call k.bodyGoal k.bodyFlags,.word [125]]

private def withName (k : DynamicKind) : List Atom :=
  .opt (.call .BindingIdentifier k.parameterFlags) :: .word [40] :: inside k

private theorem words {keywords : Grammar.Stream} (keys : StartWords k keywords)
    (hit : atObserved c k.expressionGoal [] (keywords ++ pre) t rest seen role gap kind) :
    ReachesWith c t rest seen (fun _ => false) .other (withName k) pre role gap kind := by
  generalize eq : keywords ++ pre = before at hit
  cases hit with
  | prior _ after => cases after
  | call mem _ _ sub =>
    subst before
    cases keys with
    | ordinary =>
      change _ ∈ rulesFunctionExpression at mem
      cases List.mem_singleton.mp mem
      exact (word sub).2
    | generator =>
      change _ ∈ rulesGeneratorExpression at mem
      cases List.mem_singleton.mp mem
      exact (word (word sub).2).2
    | asynchronous =>
      change _ ∈ rulesAsyncFunctionExpression at mem
      cases List.mem_singleton.mp mem
      exact (word (noLT (word sub).2)).2
    | asyncGenerator =>
      change _ ∈ rulesAsyncGeneratorExpression at mem
      cases List.mem_singleton.mp mem
      exact (word (word (noLT (word sub).2)).2).2

private theorem start {head : List Node} (h : StartNodes c k head out)
    (openParen : left.text.map Fin.val = [40])
    (hit : atObserved c k.expressionGoal [] (head.flatMap Node.span ++ left :: pre)
      t rest seen role gap kind) :
    ReachesWith c t rest seen (fun _ => false) .other (inside k) pre role gap kind := by
  cases h with
  | omitted keys =>
    rw [Ecma262.Runtime.DynamicEarlyAudit.keyword_span] at hit
    exact through_name (names := []) (.inl rfl) openParen (words keys hit)
  | named keys lic =>
    obtain ⟨w,rfl,ok⟩ := ForSites.name lic
    simp only [List.flatMap_append,Ecma262.Runtime.DynamicEarlyAudit.keyword_span,List.flatMap_cons,List.flatMap_nil,
      Node.span,List.append_nil,List.append_assoc] at hit
    exact through_name (names := [w]) (.inr ⟨w,rfl,ok⟩) openParen (words keys hit)

end Strip

/-- Invert the enclosing function prefix of an arbitrary token query,
without demanding that the rest of the expression parse successfully.
A different optional-name choice cannot move the left parenthesis.
The token, suffix, semicolon role, restriction bit and lexical category
all stay fixed. -/
theorem RawShape.strip (s : RawShape c k out xs)
    (hit : atObserved c k.expressionGoal [] (s.before.flatMap Node.span ++ pre)
      t rest seen role gap kind) :
    ReachesWith c t rest seen (fun _ => false) .other
      [.call .FormalParameters k.parameterFlags,.word [41],.word [123],
        .call k.bodyGoal k.bodyFlags,.word [125]] pre role gap kind := by
  apply Strip.start s.start s.leftWord
  simpa only [RawShape.before,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    Node.span,List.append_assoc,List.cons_append,List.nil_append] using hit

end Ecma262.Runtime.DynamicEarlyAudit
