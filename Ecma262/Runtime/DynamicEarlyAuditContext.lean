module

public import Ecma262.Runtime.DynamicEarlyAuditProject

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode Project
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Which tokens can be read after a prefix of either fragment? The
outer grammar also permits its closing punctuation at a complete
fragment. Interior queries exclude that one additional possibility. -/
structure Context (c : Config) (outer localGoal : NT) (args : List Argument)
    (front whole : Grammar.Stream) : Prop where
  initial : afterRightParen front = false
  lift : ∀ {pre t rest role gap kind}, atToken c localGoal args pre t rest role gap kind →
    atToken c outer [] (front ++ pre) t rest role gap kind
  projectObserved : ∀ {pre t rest seen role gap kind}, pre <+: whole → Interior t gap kind →
    atObserved c outer [] (front ++ pre) t rest seen role gap kind →
    atObserved c localGoal args pre t rest seen role gap kind

variable {c : Config} {k : DynamicKind} {out : Grammar.Stream} {xs : List Node}

namespace RawShape
variable (s : RawShape c k out xs)

def paramFront := s.before.flatMap Node.span
def bodyFront := s.paramFront ++ (s.params ++ [s.right,s.openBrace])

private theorem no_paren (token : Token) (neq : token.text.map Fin.val ≠ [41]) (pre : Grammar.Stream) :
    afterRightParen (pre ++ [token]) = false := by
  have h : token.text ≠ [41] := fun e => neq (by rw [e]; rfl)
  simp [afterRightParen,h]

theorem param_context :
    Context c k.expressionGoal .FormalParameters k.parameterFlags s.paramFront s.params := by
  refine ⟨?_,fun h => s.lift_params h,fun withinPre interior hit => s.project_params interior hit withinPre⟩
  simp only [paramFront,before,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Node.span,
    List.append_nil]
  exact no_paren _ (by rw [s.leftWord]; decide) _

theorem body_context :
    Context c k.expressionGoal k.bodyGoal k.bodyFlags s.bodyFront s.body := by
  constructor
  · rw [bodyFront,←List.append_assoc]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      no_paren s.openBrace (by rw [s.openWord]; decide) ((s.paramFront ++ s.params) ++ [s.right])
  · intro pre t rest role gap kind hit
    simpa only [bodyFront,paramFront,List.append_assoc,List.cons_append,List.nil_append] using s.lift_body hit
  · intro pre t rest seen role gap kind withinPre interior hit
    apply s.project_body interior _ withinPre
    simpa only [bodyFront,paramFront,List.append_assoc,List.cons_append,List.nil_append] using hit

end RawShape

namespace Context

variable {outer goal : NT} {args : List Argument} {front whole pre : Grammar.Stream}
    (ctx : Context c outer goal args front whole)
include ctx

theorem project (inside : pre <+: whole) (interior : Interior t gap kind)
    (hit : atToken c outer [] (front ++ pre) t rest role gap kind) :
    atToken c goal args pre t rest role gap kind :=
  ctx.projectObserved inside interior hit

theorem permission (inside : pre <+: whole) :
    permits c outer [] (front ++ pre) nt ↔ permits c goal args pre nt := by
  constructor
  · rintro ⟨t,role,gap,path⟩
    exact ⟨_,_,_,ctx.project inside (.inr (.inl (by simp))) path⟩
  · rintro ⟨t,role,gap,path⟩
    exact ⟨_,_,_,ctx.lift path⟩

theorem lexical (inside : pre <+: whole) :
    lexicalContext c outer [] (front ++ pre) false r tail ↔
      lexicalContext c goal args pre false r tail := by
  simp only [lexicalContext,ctx.permission inside]

theorem restricted (inside : pre <+: whole) :
    restrictedToken c outer [] (front ++ pre) t rest ↔
      restrictedToken c goal args pre t rest := by
  constructor
  · rintro ⟨role,kind,path⟩
    exact ⟨_,_,ctx.project inside (.inl rfl) path⟩
  · rintro ⟨role,kind,path⟩
    exact ⟨_,_,ctx.lift path⟩

theorem force (inside : pre <+: whole) :
    mandatory c outer [] (front ++ pre) t rest ↔ mandatory c goal args pre t rest := by
  have eq : ∀ role, atToken c outer [] (front ++ pre) semi (t :: rest) role false none ↔
      atToken c goal args pre semi (t :: rest) role false none :=
    fun _ => ⟨ctx.project inside (.inr (.inr (by unfold Delimiter.Closing; decide))),ctx.lift⟩
  simp only [mandatory,ctx.restricted inside,eq]

theorem allow (hit : allowed c goal args pre t rest) :
    allowed c outer [] (front ++ pre) t rest := by
  obtain ⟨_,_,_,h⟩ := hit
  exact ⟨_,_,_,ctx.lift h⟩

theorem probe (inside : pre <+: whole)
    (h : lookaheadAtInsertion c outer [] (front ++ pre) false pending src chunk) :
    lookaheadAtInsertion c goal args pre false pending src chunk := by
  obtain ⟨_,_,_,_,lex,step,keep,either⟩ := h
  refine ⟨_,_,_,_,(ctx.lexical inside).mp lex,step,keep,?_⟩
  exact either.imp_right fun denied suffix hit => denied suffix (ctx.allow hit)

theorem paren (before : Grammar.Stream) :
    afterRightParen (front ++ before) = afterRightParen before := by
  cases before with
  | nil => rw [List.append_nil]; exact ctx.initial
  | cons t tail => unfold afterRightParen; rw [List.getLast?_append]; rfl

theorem site (inside : pre <+: whole)
    (h : BeforeToken c outer [] (front ++ pre) t rest role) :
    BeforeToken c goal args pre t rest role := by
  cases h with
  | offending bad ok kept =>
    rw [ctx.paren] at ok
    refine .offending (fun hit => bad (ctx.allow hit)) ok ?_
    intro active
    have outerActive : LexicalDeterminism.across (front ++ pre) t = true := by
      cases pre with
      | nil => contradiction
      | cons => unfold LexicalDeterminism.across; rw [List.getLast?_append]; exact active
    obtain ⟨r,path,allowedRole⟩ := kept outerActive
    exact ⟨r,ctx.projectObserved inside (.inr (.inr (by unfold Delimiter.Closing; decide)))
      path,allowedRole⟩
  | restricted h ok => exact .restricted ((ctx.restricted inside).mp h) ok

end Context
end Ecma262.Runtime.DynamicEarlyAudit
