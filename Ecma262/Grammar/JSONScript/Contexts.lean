module

public import Ecma262.Grammar.ASI.TemplateContext
public import Ecma262.Grammar.JSONScript.Lexical
public import Ecma262.Grammar.ASI

@[expose] public section

namespace Ecma262.Grammar.JSONScript
open Runtime.JSON ASI
namespace Lexical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/- Both possible lexical goals for a noninitial position outside a
template match the same input elements in ParseJSON. -/
theorem lift_match (mem : Rule.mk [] body .always ∈ productions {} nt)
    (h : Match body src rest) : lexical {} nt src rest := by
  obtain ⟨d⟩ := h
  obtain ⟨us,eq⟩ := d.suffix
  unfold lexical
  rw [eq] at d ⊢
  exact ⟨.call mem (by simp) (by rw [empty_bind]; exact d) rfl .done⟩

theorem non_slash : starts.all (fun n => !possible .DivPunctuator n &&
    !possible .RegularExpressionLiteral n && !possible .TemplateHead n) := by decide +kernel

theorem goals_equivalent {p : CodePoint} (hp : p.val ∈ starts) :
    lexical {} .InputElementDiv (p::ps) rest ↔ lexical {} .InputElementRegExp (p::ps) rest := by
  have no := List.all_eq_true.mp non_slash _ hp
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at no
  constructor
  · intro h
    obtain ⟨r,mem,d⟩ := inspect h
    change r ∈ rulesInputElementDiv at mem
    simp only [rulesInputElementDiv,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact lift_match (body := [.call .WhiteSpace []]) (.head _) d
    · exact lift_match (body := [.call .LineTerminator []]) (.tail _ (.head _)) d
    · exact lift_match (body := [.call .Comment []]) (.tail _ (.tail _ (.head _))) d
    · exact lift_match (body := [.call .CommonToken []]) (.tail _ (.tail _ (.tail _ (.head _)))) d
    · have bad := starts_lexical (nt := .DivPunctuator) (ps := ps) (rest := rest) hp d
      rw [no.1.1] at bad
      contradiction
    · exact lift_match (body := [.call .RightBracePunctuator []])
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) d
  · intro h
    obtain ⟨r,mem,d⟩ := inspect h
    change r ∈ rulesInputElementRegExp at mem
    simp only [rulesInputElementRegExp,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact lift_match (body := [.call .WhiteSpace []]) (.head _) d
    · exact lift_match (body := [.call .LineTerminator []]) (.tail _ (.head _)) d
    · exact lift_match (body := [.call .Comment []]) (.tail _ (.tail _ (.head _))) d
    · exact lift_match (body := [.call .CommonToken []]) (.tail _ (.tail _ (.tail _ (.head _)))) d
    · exact lift_match (body := [.call .RightBracePunctuator []])
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) d
    · have bad := starts_lexical (nt := .RegularExpressionLiteral) (ps := ps) (rest := rest) hp d
      rw [no.1.2] at bad
      contradiction

theorem recontextualize (first : Starter chunk)
    (h : Longest {} .div (chunk ++ rest) chunk rest) (regexp : Bool) :
    Longest {} (chooseGoal false regexp false) (chunk ++ rest) chunk rest := by
  obtain ⟨p,ps,rfl,hp⟩ := first
  cases regexp with
  | false => exact h
  | true =>
    exact ⟨rfl,h.nonempty,(goals_equivalent hp).mp h.recognized,
      fun other d => h.maximal _ ((goals_equivalent hp).mpr d),h.afterNumber⟩

def Clean (ts : Stream) := ∀ t ∈ ts, Starter t.text

theorem Trail.clean (trail : Trail pending src ts) : Clean ts := by
  induction trail with
  | done => simp [Clean]
  | discard _ _ _ _ ih => exact ih
  | emit step _ ih =>
    intro t m
    rcases List.mem_cons.mp m with rfl | mem
    · exact step.starter
    · exact ih _ mem

theorem clean_append (h : Clean (xs ++ ys)) : Clean xs ∧ Clean ys :=
  ⟨fun t m => h t (List.mem_append_left _ m),fun t m => h t (List.mem_append_right _ m)⟩

theorem clean_cons (h : Clean xs) (head : Starter t.text) : Clean (xs ++ [t]) := by
  intro u m
  rcases List.mem_append.mp m with m | m
  · exact h _ m
  · obtain rfl := List.mem_singleton.mp m
    exact head

theorem no_continuation (clean : Clean before) :
    ¬(permits {} .Script [] before .TemplateMiddle ∨ permits {} .Script [] before .TemplateTail) := by
  apply TemplateContext.no_continuation rfl
  apply List.all_eq_true.mpr
  intro t mem
  obtain ⟨p,ps,spelling,ok⟩ := clean t mem
  have excluded : 96 ∉ starts := by decide
  rw [spelling]
  exact bne_iff_ne.mpr (fun eq => excluded (by
    cases Option.some.inj eq
    exact ok))

theorem context (clean : Clean before) :
    ∃ r, lexicalContext {} .Script [] before false r false := by
  have no := no_continuation clean
  by_cases perm : permits {} .Script [] before .RegularExpressionLiteral
  · exact ⟨true,.inr ⟨iff_of_true rfl perm,iff_of_false (by decide) no⟩⟩
  · exact ⟨false,.inr ⟨iff_of_false (by decide) perm,iff_of_false (by decide) no⟩⟩

theorem Trail.lexed (trail : Trail pending src ts) (clean : Clean before) :
    ∃ gs, Lexed {} .Script [] before false pending gs src ts (List.replicate ts.length false) := by
  induction trail generalizing before with
  | done => exact ⟨[],.eof (.inl rfl)⟩
  | discard first step skip _ ih =>
    obtain ⟨r,ctx⟩ := context clean
    obtain ⟨gs,next⟩ := ih clean
    exact ⟨(r,false)::gs,.discard ctx (recontextualize first step r) skip next⟩
  | @emit chunk rest ts pending step trail ih =>
    obtain ⟨r,ctx⟩ := context clean
    obtain ⟨gs,next⟩ := ih (clean_cons (t := tok pending chunk) clean step.starter)
    refine ⟨(r,false)::gs,?_⟩
    rw [List.length_cons,List.replicate_succ]
    exact .emit (inserted := false) ctx (by intro h; contradiction)
      (recontextualize step.starter step.longest r) step.token next

end Lexical

open Lexical

/-- Tokenize with the context demanded by the grammar at each position.
The mask identifies all punctuation as written. In particular the
semicolon is the one supplied by ParseJSON itself. -/
theorem contextual_tokens_clean {choice : NumericText.Choice} {s : JSString} {ts : JSONText.Tokens}
    (scan : JSONText.Scan choice s.val ts) :
    ∃ (goals : List (Bool × Bool)) (tokens : Stream) (lp rp semi : Token),
      Correspond {} ts tokens ∧ lp.text.map Fin.val = [40] ∧ rp.text.map Fin.val = [41] ∧
      semi.text.map Fin.val = [59] ∧
      Lexed {} .Script [] [] true [] goals (Script.wrapped s) (lp :: (tokens ++ [rp,semi]))
        (List.replicate (lp :: (tokens ++ [rp,semi])).length false) ∧
      rawTokens (lp :: (tokens ++ [rp,semi])) = Script.wrapped s ∧ Clean tokens := by
  obtain ⟨tokens,rp,semi,align,right,last,trail⟩ := suffix scan []
  have left : Emitted true [40] (UTF16.stringToCodePoints s ++ [41,59]) :=
    mark (i := 1) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) true
  have clean : Clean [tok [] [40]] := by
    intro t h
    obtain rfl := List.mem_singleton.mp h
    exact left.starter
  obtain ⟨gs,next⟩ := trail.lexed clean
  refine ⟨(false,false)::gs,tokens,tok [] [40],rp,semi,align,rfl,right,last,?_,?_,(clean_append trail.clean).1⟩
  · rw [List.length_cons,List.replicate_succ]
    exact .emit (inserted := false) (.inl rfl) (by intro h; contradiction)
      left.longest left.token next
  · change 40 :: rawTokens (tokens ++ [rp,semi]) = _
    rw [trail.reconstruct]
    rfl

theorem contextual_tokens {choice : NumericText.Choice} {s : JSString} {ts : JSONText.Tokens}
    (scan : JSONText.Scan choice s.val ts) :
    ∃ (goals : List (Bool × Bool)) (tokens : Stream) (lp rp semi : Token),
      Correspond {} ts tokens ∧ lp.text.map Fin.val = [40] ∧ rp.text.map Fin.val = [41] ∧
      semi.text.map Fin.val = [59] ∧
      Lexed {} .Script [] [] true [] goals (Script.wrapped s) (lp :: (tokens ++ [rp,semi]))
        (List.replicate (lp :: (tokens ++ [rp,semi])).length false) ∧
      rawTokens (lp :: (tokens ++ [rp,semi])) = Script.wrapped s := by
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,lex,raw,_⟩ :=
    contextual_tokens_clean (s := s) scan
  exact ⟨gs,tokens,lp,rp,semi,align,left,right,last,lex,raw⟩

/-- A grammar witness using the actual lexical context, retaining
every code point of the wrapped script, including all whitespace. -/
theorem contextual_witness (ok : Parser.document choice s = some tree) :
    ∃ w : Script.Witness s, w.config = {} ∧
      Lexed {} .Script [] [] true [] w.contexts (Script.wrapped s) w.tokens
        (List.replicate w.tokens.length false) ∧ rawTokens w.tokens = Script.wrapped s := by
  obtain ⟨ts,scan,expr⟩ := (JSONText.document_tree _ _ _).mp ok
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,lexed,raw⟩ := contextual_tokens (s := s) scan
  obtain ⟨parse⟩ := wrapped expr align left right last
  exact ⟨⟨{},rfl,gs,_,lexed.scan,parse⟩,rfl,lexed,raw⟩

end Ecma262.Grammar.JSONScript
