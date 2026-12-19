module

public import Ecma262.Grammar.Chart.SingleExpression.Flags
public import Ecma262.Grammar.TriviaAudit.Goals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression.Bound
open TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {c : Config} {src mid rest more chunk : Source}

/-- Track the closing slash without interpreting patterns. A slash
inside a class or escaped with a backslash does not start the flags.
The dead state rules out extending a token beyond its flags. -/
private inductive Mode where
  | start | body | quoted | bracket | escaped | flags | dead

private def step : Mode → CodePoint → Mode
  | .start, _ => .body
  | .body, p =>
    if p.val = 47 then .flags else if p.val = 92 then .quoted
    else if p.val = 91 then .bracket else .body
  | .quoted, _ => .body
  | .bracket, p =>
    if p.val = 92 then .escaped else if p.val = 93 then .body else .bracket
  | .escaped, _ => .bracket
  | .flags, p => if stop [p] then .dead else .flags
  | .dead, _ => .dead

private def Moves (i j : Mode) (xs ys : Source) :=
  ∃ part, xs = part ++ ys ∧ part.foldl step i = j

private theorem Moves.trans (a : Moves i j src mid) (b : Moves j k mid rest) : Moves i k src rest := by
  obtain ⟨x,rfl,h⟩ := a
  obtain ⟨y,rfl,k⟩ := b
  exact ⟨x ++ y,by simp,by rw [List.foldl_append,h,k]⟩

private theorem series {rest : Source} {list elem : NT} (i : Mode)
    (rules : productions c list = [⟨[],[],.always⟩,⟨[],[.call list [],.call elem []],.always⟩])
    (one : ∀ {s t}, lexical c elem s t → Moves i i s t ∧ t.length < s.length)
    (yes : lexical c list src rest) : Moves i i src rest := by
  rcases (alternatives rules).mp yes with ⟨done⟩|pair
  · have eq := Notation.input_inj (Notation.empty_iff.mp done)
    exact ⟨[],eq,rfl⟩
  · obtain ⟨part,before,after⟩ := (seq _).mp pair
    obtain ⟨last,short⟩ := one after
    obtain ⟨_,eq⟩ := suffix before
    exact (series i rules one before).trans last
termination_by src.length - rest.length
decreasing_by simp only [eq,List.length_append] at *; omega

private theorem plain (yes : lexical c .RegularExpressionNonTerminator src rest) :
    ∃ p, src = p::rest := by
  obtain ⟨p,e,_⟩ := (exclude (words := [[10],[13],[8232],[8233]]) rfl).mp yes
  exact ⟨p,e⟩

private theorem escape (yes : lexical c .RegularExpressionBackslashSequence src rest) :
    ∃ p, src = 92::p::rest := by
  obtain ⟨_,a,b⟩ := (seq _).mp ((singleton
    (body := [.chars [92],.call .RegularExpressionNonTerminator []]) rfl).mp yes)
  obtain ⟨p,e⟩ := plain b
  exact ⟨p,by rw [(fixed [92]).mp a,e];rfl⟩

private theorem atom {ban : List (List Nat)}
    (yes : lexical c .RegularExpressionNonTerminator src rest)
    (part : input src = span ++ input rest)
    (ok : Condition.holds c (spelling span) (.exclude ban)) :
    ∃ p, src = p::rest ∧ [p.val] ∉ ban := by
  obtain ⟨p,rfl⟩ := plain yes
  have eq : span = input [p] := List.append_cancel_right part.symm
  subst span
  exact ⟨p,rfl,by simpa [Condition.holds,spelling,input] using ok⟩

private theorem classChar (h : lexical c .RegularExpressionClassChar src rest) :
    Moves .bracket .bracket src rest ∧ rest.length < src.length := by
  obtain ⟨r,_,m,e,_,sub,ok⟩ := Notation.alternative_iff.mp h
  change r ∈ rulesRegularExpressionClassChar at m
  simp only [rulesRegularExpressionClassChar,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨p,rfl,except⟩ := atom sub e ok
    simp at except
    exact ⟨⟨[p],rfl,by simp [step,except]⟩,by simp⟩
  · obtain ⟨p,rfl⟩ := escape sub
    exact ⟨⟨[92,p],rfl,rfl⟩,by simp; omega⟩

private theorem bracket (h : lexical c .RegularExpressionClass src rest) :
    Moves .body .body src rest ∧ rest.length < src.length := by
  obtain ⟨_,a,b⟩ := (seq _).mp ((singleton
    (body := [.chars [91],.call .RegularExpressionClassChars [],.chars [93]]) rfl).mp h)
  obtain ⟨_,middle,last⟩ := (seq _).mp b
  obtain ⟨part,e,move⟩ := series (list := .RegularExpressionClassChars) .bracket rfl classChar middle
  rw [(fixed [91]).mp a,e,(fixed [93]).mp last]
  refine ⟨⟨91 :: (part ++ [93]),by simp,?_⟩,by simp;omega⟩
  change (part ++ [93]).foldl step .bracket = _
  rw [List.foldl_append,move]
  rfl

private theorem character {n : NT} {ban : List (List Nat)}
    (rules : productions c n =
      [⟨[],[.call .RegularExpressionNonTerminator []],.exclude ban⟩,
       ⟨[],[.call .RegularExpressionBackslashSequence []],.always⟩,
       ⟨[],[.call .RegularExpressionClass []],.always⟩])
    (excludeSlash : [47] ∈ ban) (excludeEscape : [92] ∈ ban) (excludeLeft : [91] ∈ ban)
    (h : lexical c n src rest) : Moves .body .body src rest ∧ rest.length < src.length := by
  obtain ⟨r,_,m,e,_,sub,ok⟩ := Notation.alternative_iff.mp h
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨p,rfl,except⟩ := atom sub e ok
    have a : p.val ≠ 47 := fun eq => except (eq.symm ▸ excludeSlash)
    have b : p.val ≠ 92 := fun eq => except (eq.symm ▸ excludeEscape)
    have d : p.val ≠ 91 := fun eq => except (eq.symm ▸ excludeLeft)
    exact ⟨⟨[p],rfl,by simp [step,a,b,d]⟩,by simp⟩
  · obtain ⟨p,rfl⟩ := escape sub
    exact ⟨⟨[92,p],rfl,rfl⟩,by simp; omega⟩
  · exact bracket sub

private theorem body (h : lexical c .RegularExpressionBody src rest) :
    Moves .body .body src rest := by
  obtain ⟨_,first,more⟩ := (seq _).mp ((singleton
    (body := [.call .RegularExpressionFirstChar [],.call .RegularExpressionChars []]) rfl).mp h)
  have begin := character (n := .RegularExpressionFirstChar) (ban := [[42],[92],[47],[91]])
    rfl (by decide) (by decide) (by decide) first
  exact begin.1.trans (series (list := .RegularExpressionChars) .body rfl
    (character (n := .RegularExpressionChar) (ban := [[92],[47],[91]]) rfl
      (by decide) (by decide) (by decide)) more)

private theorem flag (h : lexical c .IdentifierPartChar src rest) :
    Moves .flags .flags src rest ∧ rest.length < src.length := by
  rcases (alternatives (body := [.call .UnicodeIDContinue []]) (other := [.chars [36]]) rfl).mp h
    with unicode | dollar
  · obtain ⟨d⟩ := (singleton (nt := .UnicodeIDContinue) (body := [.char .idContinue]) rfl).mp unicode
    generalize h : input src = before at d
    cases d with
    | @char _ _ _ _ _ p ok next =>
      cases next
      have head : src = p :: rest := Notation.input_inj h
      exact ⟨⟨[p],head,by simp [step,stop,ok]⟩,by simp [head]⟩
  · rw [(fixed [36]).mp dollar]
    exact ⟨⟨[36],rfl,rfl⟩,by simp⟩

private theorem runs (h : lexical c .RegularExpressionLiteral src rest) :
    Moves .start .flags src rest := by
  obtain ⟨_,a,b⟩ := (seq _).mp ((singleton
    (body := [.chars [47],.call .RegularExpressionBody [],.chars [47],.call .RegularExpressionFlags []])
    rfl).mp h)
  obtain ⟨_,main,last⟩ := (seq _).mp b
  obtain ⟨_,close,flags⟩ := (seq _).mp last
  have start : Moves .start .body src _ := ⟨[47],(fixed [47]).mp a,rfl⟩
  have finish : Moves .body .flags _ _ := ⟨[47],(fixed [47]).mp close,rfl⟩
  exact start.trans ((body main).trans
    (finish.trans (series (list := .RegularExpressionFlags) .flags rfl flag flags)))

private theorem dead (x : Source) : x.foldl step .dead = .dead := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Every competing prefix reaches the flags state. From that state a
non-flag forces permanent rejection, even if further slashes follow. -/
theorem maximal (h : lexical c .RegularExpressionLiteral src rest)
    (boundary : stop rest = true) (q : lexical c .RegularExpressionLiteral src more) :
    rest.length ≤ more.length := by
  obtain ⟨x,a,hx⟩ := runs h
  obtain ⟨y,b,hy⟩ := runs q
  rcases List.append_eq_append_iff.mp (a.symm.trans b) with ⟨extra,rfl,rfl⟩ | ⟨extra,rfl,rfl⟩
  · cases extra with
    | nil => exact Nat.le_refl _
    | cons p ps =>
      have bad : stop [p] = true := boundary
      rw [List.foldl_append,hx,List.foldl_cons,step,ite_eq_left bad,dead] at hy
      contradiction
  · simp

end Ecma262.Grammar.Chart.SingleExpression.Bound
