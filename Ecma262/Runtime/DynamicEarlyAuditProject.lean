module

public import Ecma262.Runtime.DynamicEarlyAuditStrip
public import Ecma262.Runtime.DynamicEarlyAuditLift
public import Ecma262.Runtime.DynamicEarlyAuditWindows
public import Ecma262.Runtime.DynamicEarlyAuditBalance

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Project
open Grammar ASI SourceCode Balance

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The queries needed for lexical goals and restricted productions
cannot be answered by a literal closing delimiter in the outer rule. -/
def Interior (t : Token) (gap : Bool) (kind : Option NT) : Prop :=
  gap = true ∨ kind ≠ none ∨ ¬Delimiter.Closing t

private theorem not_word (interior : Interior t false none) (pair : Pair)
    (eq : t.text.map Fin.val = [pair.right]) : False := by
  rcases interior with g|k|n
  · contradiction
  · contradiction
  · cases pair with
    | paren => exact n (.inl eq)
    | brace => exact n (.inr eq)

abbrev Path (c : Config) (row : List Atom) (pre : Grammar.Stream)
    (t : Token) (rest : Grammar.Stream) (seen : Token) (role : SemicolonRole) (gap : Bool)
    (kind : Option NT) := ReachesWith c t rest seen (fun _ => false) .other row pre role gap kind

theorem single (past : Derives c env [.word w] (part ++ more) more) :
    ∃ x, part = [x] ∧ x.text.map Fin.val = w := by
  obtain ⟨d⟩ := past
  generalize eq : part ++ more = all at d
  cases d with
  | word h next =>
    cases next
    exact ⟨_,List.append_cancel_right (eq.trans (by rfl : _ = [_] ++ _)),h⟩

theorem locate (pair : Pair) (syn : LexicalAudit.syntactic nt)
    (interior : Interior t gap kind)
    (hit : Path c (.call nt args :: .word [pair.right] :: tail) pre t rest seen role gap kind) :
    atObserved c nt args pre t rest seen role gap kind ∨
    ∃ part w more, pre = part ++ w :: more ∧ Balanced pair part ∧
      w.text.map Fin.val = [pair.right] ∧ Path c tail more t rest seen role gap kind := by
  cases hit with
  | call rule on check sub => exact .inl (.call rule on check sub)
  | prior past next =>
    cases next with
    | word eq => exact (not_word interior pair eq).elim
    | prior token path =>
      obtain ⟨w,rfl,word⟩ := single token
      exact .inr ⟨_,_,_,rfl,Balance.fragment pair syn past,word,path⟩

theorem within (pair : Pair) (syn : LexicalAudit.syntactic nt)
    (interior : Interior t gap kind)
    (hit : Path c (.call nt args :: .word [pair.right] :: tail) pre t rest seen role gap kind)
    (balanced : Balanced pair (pre ++ later)) :
    atObserved c nt args pre t rest seen role gap kind := by
  rcases locate pair syn interior hit with done|⟨_,_,more,rfl,bal,word,_⟩
  · exact done
  · exact (bal.no_cross word balanced.prefix (tail := more ++ later) (by rw [List.append_assoc]; rfl)).elim

end Ecma262.Runtime.DynamicEarlyAudit.Project

namespace Ecma262.Runtime.DynamicEarlyAudit.RawShape
open Grammar ASI SourceCode Balance Project
variable {c : Config} {k : DynamicKind} {out : Grammar.Stream} {xs : List Node}
    (s : RawShape c k out xs)

theorem params_balanced (pair : Pair) : Balanced pair s.params := by
  obtain ⟨p,_⟩ := Delimiter.standalone rfl s.parameter (.inl s.rightWord)
  exact parameters pair p

theorem body_balanced (pair : Pair) : Balanced pair s.body := by
  obtain ⟨p,_⟩ := Delimiter.standalone (by cases k <;> rfl) s.code (.inr s.closeWord)
  exact Balance.body pair k p

def innerRow (kind : DynamicKind) : List Atom :=
  [.call .FormalParameters kind.parameterFlags,.word [41],.word [123],
    .call kind.bodyGoal kind.bodyFlags,.word [125]]

theorem inside_body (interior : Interior t gap kind)
    (hit : Path c (innerRow k) (s.params ++ s.right :: s.openBrace :: pre) t rest seen role gap kind)
    (withinBody : pre <+: s.body) :
    atObserved c k.bodyGoal k.bodyFlags pre t rest seen role gap kind := by
  rcases locate .paren rfl interior hit with first|⟨part,w,more,eq,bal,word,next⟩
  · exact ((s.params_balanced .paren).no_cross s.rightWord (Balance.before .paren rfl first) rfl).elim
  obtain ⟨_,_,rfl⟩ := (s.params_balanced .paren).split bal s.rightWord word eq
  obtain ⟨later,eqbody⟩ := withinBody
  apply within .brace (by cases k <;> rfl) interior (Strip.word next).2 (later := later)
  rw [eqbody]
  exact s.body_balanced .brace

theorem project_params (interior : Interior t gap kind)
    (hit : atObserved c k.expressionGoal [] (s.before.flatMap Node.span ++ pre) t rest seen role gap kind)
    (withinParams : pre <+: s.params) :
    atObserved c .FormalParameters k.parameterFlags pre t rest seen role gap kind := by
  obtain ⟨later,eq⟩ := withinParams
  apply within .paren rfl interior (s.strip hit) (later := later)
  rw [eq]
  exact s.params_balanced .paren

theorem project_body (interior : Interior t gap kind)
    (hit : atObserved c k.expressionGoal [] (s.before.flatMap Node.span ++
      (s.params ++ s.right :: s.openBrace :: pre)) t rest seen role gap kind)
    (withinBody : pre <+: s.body) :
    atObserved c k.bodyGoal k.bodyFlags pre t rest seen role gap kind :=
  s.inside_body interior (s.strip hit) withinBody

end Ecma262.Runtime.DynamicEarlyAudit.RawShape
