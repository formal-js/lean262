module

public import Ecma262.RegExp.Reader.Escape.TrailingPatterns

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Trailing
open Grammar Respell

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/- A RegularExpressionLiteral cannot contain a line terminator in its
body, including in a class or as the second character of an escape. -/
namespace NoLine

def bodyNT : NT → Bool
  | .RegularExpressionBody | .RegularExpressionFirstChar | .RegularExpressionChars
  | .RegularExpressionChar | .RegularExpressionBackslashSequence
  | .RegularExpressionClass | .RegularExpressionClassChars | .RegularExpressionClassChar
  | .RegularExpressionNonTerminator => true
  | _ => false

def fits : Atom → Bool
  | .call nt _ => bodyNT nt
  | .chars xs => xs.all fun n => ![10,13,8232,8233].contains n
  | _ => false

theorem closed (nt : NT) : (!bodyNT nt || nt == .RegularExpressionNonTerminator ||
    (productions {} nt).all (fun r => r.rhs.all fits)) = true := by
  cases nt <;> rfl

def Clean (ps : Source) := ∀ p ∈ ps, Printable.NonTerminator p

variable {ρ : Env} {body : List Atom} {start rest : Grammar.Stream}

theorem one {r : Rule} {part : Grammar.Stream} (mem : r ∈ productions {} .RegularExpressionNonTerminator)
    (d : Chart.D {} ρ r.rhs (part ++ rest) rest)
    (check : r.check.holds {} (Grammar.spelling part) = true) :
    ∃ ps, part = input ps ∧ Clean ps := by
  change r ∈ rulesRegularExpressionNonTerminator at mem
  cases List.mem_singleton.mp mem
  obtain ⟨r,s,mem,eq,_,⟨sub⟩,_⟩ := Notation.alternative_iff.mp
    (show Derives {} ρ [.call .SourceCharacter []] (part ++ rest) rest from ⟨d⟩)
  change r ∈ rulesSourceCharacter at mem
  cases List.mem_singleton.mp mem
  obtain ⟨p,tree⟩ := Mixed.Inverse.source sub
  have span := List.append_cancel_right sub.forest_span
  rw [tree,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at span
  subst part
  exact ⟨[p],rfl,by simpa [Clean,Printable.NonTerminator,Condition.holds,Grammar.spelling,input] using check⟩

theorem sound (d : Chart.D {} ρ body start rest) (ok : body.all fits) :
    ∃ ps, start = input ps ++ rest ∧ Clean ps := by
  induction d with
  | done => exact ⟨[],rfl,by simp [Clean]⟩
  | @chars _ _ _ _ _ ps h _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨qs,e,good⟩ := ih tail
    refine ⟨ps ++ qs,by rw [e,show input (ps ++ qs) = input ps ++ input qs from List.map_append,List.append_assoc],
      List.forall_mem_append.mpr ⟨?_,good⟩⟩
    rw [← h] at head
    simpa [fits,Printable.NonTerminator,List.all_eq_true] using head
  | @call nt r ρ args part tail body rest mem _ sub check _ first second =>
    obtain ⟨keep,ok⟩ := Bool.and_eq_true_iff.mp ok
    change bodyNT nt = true at keep
    have hdr : ∃ ps, part = input ps ∧ Clean ps := by
      by_cases h : nt = .RegularExpressionNonTerminator
      · subst nt; exact one mem sub check
      have all := closed nt
      simp [keep,h] at all
      obtain ⟨ps,e,clean⟩ := first (List.all_eq_true.mpr (all r mem))
      exact ⟨ps,List.append_cancel_right e,clean⟩
    obtain ⟨ps,rfl,a⟩ := hdr
    obtain ⟨qs,e,b⟩ := second ok
    exact ⟨ps ++ qs,by rw [e,show input (ps ++ qs) = input ps ++ input qs from List.map_append,List.append_assoc],
      List.forall_mem_append.mpr ⟨a,b⟩⟩
  | _ => contradiction

private theorem givenBody {left right flags cs ns e f g} {qs ps : Source}
    (value : bodyText (.production .RegularExpressionLiteral start e
      [.terminal left,.production .RegularExpressionBody (input qs) f cs,
       .terminal right,.production .RegularExpressionFlags flags g ns]) = some ps) (good : Clean qs) :
    Clean ps := by
  simp only [bodyText,literalText,lexicalLiteralText,Mixed.Printed.source_text,bind,Option.bind,pure,
    guard,Option.map] at value
  by_cases a : (sourceText left == [47] && sourceText right == [47]) = true
  case neg => rw [ite_eq_right a] at value;contradiction
  rw [ite_eq_left a] at value
  by_cases b : (!qs.isEmpty && sourceText start == [47] ++ qs ++ [47] ++ sourceText flags) = true
  case neg => rw [ite_eq_right b] at value;contradiction
  rw [ite_eq_left b] at value
  change some qs = some ps at value
  cases Option.some.inj value
  exact good

private theorem extract {ts : Grammar.Stream} {e : Env} {ps : Source}
    (d : Chart.D {} ρ [.chars [47],.call .RegularExpressionBody [],.chars [47],
      .call .RegularExpressionFlags []] ts rest)
    (value : bodyText (.production .RegularExpressionLiteral start e d.forest) = some ps) : Clean ps := by
  cases d with
  | chars _ first =>
    cases first with
    | @call _ r _ _ part suffix _ _ mem _ sub _ next =>
      change r ∈ rulesRegularExpressionBody at mem
      cases List.mem_singleton.mp mem
      obtain ⟨qs,span,good⟩ := sound sub rfl
      cases List.append_cancel_right span
      cases next with
      | chars _ after =>
        cases after with
        | call _ _ _ _ ending =>
          cases ending
          simp only [Derivation.forest] at value
          exact givenBody value good

theorem literalBody {ps : Source} (d : Parse {} .RegularExpressionLiteral [] start)
    (value : bodyText (root d) = some ps) : Clean ps := by
  cases d with
  | call mem _ sub _ next =>
    cases next
    change _ ∈ rulesRegularExpressionLiteral at mem
    cases List.mem_singleton.mp mem
    exact extract sub value

end NoLine



def Ordinary (xs : Units) := PlainText (xs.map UTF16.single)
def Visible (xs : Units) := ∀ u ∈ xs, u.val ∉ [47,10,13,8232,8233]

variable {xs : Units} {u : Unit16} {s flags : JSString}

/-- A pending high surrogate at the end of the prefix never combines
with the backslash. A final lone surrogate is retained as well. -/
theorem points (eq : s.val = xs ++ [92,u]) :
    UTF16.stringToCodePoints s = (UTF16.scan xs).map UTF16.Read.point ++ [92,UTF16.single u] := by
  have append : UTF16.scan (xs ++ [92,u]) = UTF16.scan xs ++ UTF16.scan [92,u] := by
    clear eq
    induction xs using UTF16.scan.induct with
    | case1 => rfl
    | case2 x => simp [UTF16.scan,show ¬UTF16.trail 92 by decide]
    | case3 x y rest h ih => simp [UTF16.scan,h,ih]
    | case4 x y rest h ih =>
      rw [List.cons_append,List.cons_append,UTF16.scan,dite_eq_right h]
      rw [List.cons_append] at ih
      rw [ih]
      conv => rhs; rw [UTF16.scan,dite_eq_right h,List.cons_append]
  rw [UTF16.stringToCodePoints,eq,append,List.map_append]
  exact congrArg (_ ++ ·) (Leading.points u)

theorem plainPoint (ok : Ordinary xs) (seen : Visible xs) (p : CodePoint)
    (mem : p ∈ (UTF16.scan xs).map UTF16.Read.point) :
    p.val ∉ [10,13,8232,8233,92,47,91,42] := by
  by_cases hi : p.val < 65536
  · have part : (⟨p.val,hi⟩ : Unit16) ∈ xs := by
      obtain ⟨r,here,rfl⟩ := List.mem_map.mp mem
      rw [← UTF16.scan_roundtrip xs]
      exact List.mem_flatMap.mpr ⟨r,here,by simp [UTF16.encode,hi]⟩
    have simple := (ok _ (List.mem_map_of_mem part)).simple
    have vis := seen _ part
    simp [Mixed.Simple,UTF16.single] at simple vis
    simp;omega
  · simp;omega

theorem lexical (eq : s.val = xs ++ [92,u]) (ok : Ordinary xs) (seen : Visible xs)
    (valid : validFlags flags = true) (legal : Leading.Admissible u) : Escape.literal s flags := by
  apply Printable.lexical _ valid
  rw [points eq]
  have tail : Printable.Body [92,UTF16.single u] := ⟨_,[],rfl,.escaped _ legal,.nil⟩
  generalize e : (UTF16.scan xs).map UTF16.Read.point = ps
  cases ps with
  | nil => exact tail
  | cons p ps =>
    apply Mixed.body_more _ tail
    have all (q : CodePoint) (m : q ∈ p :: ps) := plainPoint ok seen q (e.symm ▸ m)
    exact Printable.ordinary _ _ (fun h => all p (.head _) (by simp [h])) (by
      intro q m
      have clean := all q m
      simp at clean ⊢
      omega)

theorem admissible (eq : s.val = xs ++ [92,u]) (written : Escape.literal s flags) :
    Leading.Admissible u := by
  obtain ⟨d,h,_⟩ := written
  have clean := NoLine.literalBody d h
  rw [points eq] at clean
  exact clean (UTF16.single u) (List.mem_append_right _ (.tail _ (.head _)))

end Ecma262.RegExp.Reader.Trailing
