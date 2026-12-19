module

public import Ecma262.Runtime.DynamicEarlyAuditLiftDelimiter
public import Ecma262.Grammar.Notation.Terminals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Config} {k : DynamicKind} {t : Token} {role : SemicolonRole} {gap : Bool}
    {kind : Option NT} {pre rest out : Grammar.Stream} {xs : List Node} {nt : NT}
    {args : List Argument} {ρ : Env}

namespace Lift

private theorem keyword {text : List Nat}
    (ok : Derives c ρ [.word text] (out ++ rest) rest) (more : Grammar.Stream) :
    Derives c ρ [.word text] (out ++ more) more := by
  obtain ⟨w,eq,word⟩ := Notation.word_iff.mp ok
  have one : out = [w] := List.append_cancel_right (bs := rest) eq
  subst out
  exact ⟨.word word .done⟩

private theorem identifier (ok : Derives c ρ [.call .Identifier []] (out ++ rest) rest)
    (more : Grammar.Stream) : Derives c ρ [.call .Identifier []] (out ++ more) more := by
  obtain ⟨r,part,mem,eq,on,d,valid⟩ := Notation.alternative_iff.mp ok
  change r ∈ rulesIdentifier at mem
  cases List.mem_singleton.mp mem
  cases List.append_cancel_right eq
  obtain ⟨w,eq,lex⟩ := Notation.token_iff.mp d
  have one : out = [w] := List.append_cancel_right (bs := rest) eq
  subst out
  exact Notation.alternative_iff.mpr ⟨_,_,.head _,rfl,on,Notation.token_iff.mpr ⟨_,rfl,lex⟩,valid⟩

/-- The intervening optional function name is exactly one token. Its
reserved-word check and lexical derivation are independent of the
syntax stream after it, even if the name includes escape sequences. -/
theorem binding (lic : Licensed c .BindingIdentifier (bindArgs c ρ args) out rest xs)
    (more : Grammar.Stream) :
    Derives c ρ [.call .BindingIdentifier args] (out ++ more) more := by
  obtain ⟨r,mem,on,ok,d,_⟩ := lic
  have body : Derives c (bindArgs c ρ args) r.rhs (out ++ more) more := by
    change r ∈ rulesBindingIdentifier at mem
    simp only [rulesBindingIdentifier,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact identifier ⟨d⟩ _
    · exact keyword ⟨d⟩ _
    · exact keyword ⟨d⟩ _
  obtain ⟨d'⟩ := body
  exact ⟨.call mem on d' ok .done⟩

private abbrev Path (c : Config) (t : Token) (rest : Grammar.Stream)
    (row : List Atom) (pre : Grammar.Stream) (role : SemicolonRole) (gap : Bool)
    (kind : Option NT) :=
  Reaches c t rest (fun _ => false) .other row pre role gap kind

private theorem more (hit : atToken c nt args pre t rest role gap kind) (row : List Atom) :
    Path c t rest (.call nt args :: row) pre role gap kind := by
  cases hit with
  | call mem enabled ok sub => exact .call mem enabled ok sub
  | prior _ after => cases after

private theorem word {w : Token} {text : List Nat} {row : List Atom}
    (eq : w.text.map Fin.val = text) (hit : Path c t rest row pre role gap kind) :
    Path c t rest (.word text :: row) (w :: pre) role gap kind :=
  .prior (part := [w]) ⟨.word eq .done⟩ hit

private theorem same {w : Token} {row : List Atom} (ok : w.lineBefore = false)
    (hit : Path c t rest row (w :: pre) role gap kind) :
    Path c t rest (.noLT :: row) (w :: pre) role gap kind :=
  .prior (part := []) ⟨.noLT (by simpa [sameLine] using ok) .done⟩ hit

def inside (k : DynamicKind) : List Atom :=
  [.call .FormalParameters k.parameterFlags,.word [41],.word [123],
    .call k.bodyGoal k.bodyFlags,.word [125]]

private def name (k : DynamicKind) : List Atom :=
  .opt (.call .BindingIdentifier k.parameterFlags) :: .word [40] :: inside k

private theorem startWords {words : Grammar.Stream} (h : StartWords k words)
    (hit : Path c t rest (name k) pre role gap kind) :
    atToken c k.expressionGoal [] (words ++ pre) t rest role gap kind := by
  cases h with
  | ordinary fn =>
    exact .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial (word fn hit)
  | generator fn star =>
    exact .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial (word fn (word star hit))
  | asynchronous a line fn =>
    exact .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial
      (word a (same line (word fn hit)))
  | asyncGenerator a line fn star =>
    exact .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial
      (word a (same line (word fn (word star hit))))

private theorem head {head : List Node} (start : StartNodes c k head out)
    (hit : Path c t rest (.word [40] :: inside k) pre role gap kind) :
    atToken c k.expressionGoal [] (head.flatMap Node.span ++ pre) t rest role gap kind := by
  cases start with
  | omitted keys =>
    rw [Ecma262.Runtime.DynamicEarlyAudit.keyword_span]
    exact startWords keys (.prior (part := []) ⟨.skip .done⟩ hit)
  | @named words ts tail inner keys lic =>
    simp only [List.flatMap_append,Ecma262.Runtime.DynamicEarlyAudit.keyword_span,List.flatMap_cons,List.flatMap_nil,
      Node.span,List.append_nil,List.append_assoc]
    obtain ⟨d⟩ := binding (ρ := fun _ => false) (args := k.parameterFlags) lic (pre ++ t :: rest)
    exact startWords keys (.prior (part := ts) ⟨.take d⟩ hit)

theorem outer (s : RawShape c k out xs)
    (hit : Path c t rest (inside k) pre role gap kind) :
    atToken c k.expressionGoal [] (s.before.flatMap Node.span ++ pre) t rest role gap kind := by
  simpa only [RawShape.before,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    Node.span,List.append_assoc,List.cons_append,List.nil_append] using
    head s.start (word s.leftWord hit)

end Lift

namespace RawShape
open Lift
variable (s : RawShape c k out xs)

/-- Prefix contexts embed with the very same queried token, continuation,
semicolon role, line restriction and lexical category. The containing
production need not have a complete parse after the queried token. -/
theorem lift_params (hit : atToken c .FormalParameters k.parameterFlags pre t rest role gap kind) :
    atToken c k.expressionGoal [] (s.before.flatMap Node.span ++ pre) t rest role gap kind :=
  outer s (more hit _)

theorem lift_body (hit : atToken c k.bodyGoal k.bodyFlags pre t rest role gap kind) :
    atToken c k.expressionGoal [] (s.before.flatMap Node.span ++
      (s.params ++ s.right :: s.openBrace :: pre)) t rest role gap kind := by
  have lic := Delimiter.transport (by rfl) s.parameter (.inl s.rightWord)
    (s.openBrace :: (pre ++ t :: rest))
  obtain ⟨r,mem,on,check,d,_⟩ := lic
  exact outer s (.prior (part := s.params) ⟨.call mem on d check .done⟩
    (word s.rightWord (word s.openWord (more hit _))))

theorem lift_params_permits (hit : permits c .FormalParameters k.parameterFlags pre nt) :
    permits c k.expressionGoal [] (s.before.flatMap Node.span ++ pre) nt := by
  obtain ⟨_,_,_,path⟩ := hit
  exact ⟨_,_,_,s.lift_params path⟩

theorem lift_params_allowed (hit : allowed c .FormalParameters k.parameterFlags pre t rest) :
    allowed c k.expressionGoal [] (s.before.flatMap Node.span ++ pre) t rest := by
  obtain ⟨_,_,_,path⟩ := hit
  exact ⟨_,_,_,s.lift_params path⟩

theorem lift_params_restrictedToken (hit : restrictedToken c .FormalParameters k.parameterFlags pre t rest) :
    restrictedToken c k.expressionGoal [] (s.before.flatMap Node.span ++ pre) t rest := by
  obtain ⟨_,_,path⟩ := hit
  exact ⟨_,_,s.lift_params path⟩

theorem lift_body_permits (hit : permits c k.bodyGoal k.bodyFlags pre nt) :
    permits c k.expressionGoal [] (s.before.flatMap Node.span ++
      (s.params ++ s.right :: s.openBrace :: pre)) nt := by
  obtain ⟨_,_,_,path⟩ := hit
  exact ⟨_,_,_,s.lift_body path⟩

theorem lift_body_allowed (hit : allowed c k.bodyGoal k.bodyFlags pre t rest) :
    allowed c k.expressionGoal [] (s.before.flatMap Node.span ++
      (s.params ++ s.right :: s.openBrace :: pre)) t rest := by
  obtain ⟨_,_,_,path⟩ := hit
  exact ⟨_,_,_,s.lift_body path⟩

theorem lift_body_restrictedToken (hit : restrictedToken c k.bodyGoal k.bodyFlags pre t rest) :
    restrictedToken c k.expressionGoal [] (s.before.flatMap Node.span ++
      (s.params ++ s.right :: s.openBrace :: pre)) t rest := by
  obtain ⟨_,_,path⟩ := hit
  exact ⟨_,_,s.lift_body path⟩

end RawShape
end Ecma262.Runtime.DynamicEarlyAudit
