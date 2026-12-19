module

public import Ecma262.Grammar.Tree
public import Ecma262.Grammar.Chart.SingleExpression.Flags
public import Ecma262.Grammar.FormatControls.Reads

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression.Lexer
open FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {c : Config} {p : CodePoint} {n k : NT} {s x y : Source}

/-- A prefix and a replayable derivation of precisely those code points.
An incomplete or malformed token never serves as negative evidence. -/
structure Span (c : Config) (n : NT) (s : Source) where
  part : Source
  rest : Source
  split : s = part ++ rest
  read : Reads c n part

private def chain (m : ⟨[],[.call k []],.always⟩ ∈ productions c n)
    (b : Reads c k x) : Reads c n x := by
  intro env body rest finish next
  exact .call (part := input x) (ts := rest) m (by simp) (b .done) rfl next

def pair {a b : NT}
    (m : ⟨[],[.call a [],.call b []],.always⟩ ∈ productions c n)
    (left : Reads c a x) (right : Reads c b y) : Reads c n (x ++ y) := by
  intro env body rest finish next
  refine .call (part := input (x ++ y)) (ts := rest) m (by simp) ?_ rfl next
  rw [show input (x ++ y) = input x ++ input y from List.map_append,List.append_assoc]
  exact left (right .done)

private def nonTerminator (ok : [[10],[13],[8232],[8233]].contains [p.val] = false) :
    Reads c .RegularExpressionNonTerminator [p] := by
  intro env body rest finish next
  refine .call (part := input [p]) (ts := rest)
    (r := ⟨[],_,.exclude [[10],[13],[8232],[8233]]⟩) (.head _) (by simp) ?_ ?_ next
  · exact Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.char rfl .done) rfl .done
  · change (![[10],[13],[8232],[8233]].contains [p.val]) = true
    rw [ok]; rfl

private def atom (ban : List (List Nat))
    (m : ⟨[],[.call .RegularExpressionNonTerminator []],.exclude ban⟩ ∈ productions c n)
    (b : Reads c .RegularExpressionNonTerminator [p]) (ok : ban.contains [p.val] = false) :
    Reads c n [p] := by
  intro env body rest finish next
  exact .call (part := input [p]) (ts := rest) m (by simp)
    (b .done) (by change (!ban.contains [p.val]) = true; rw [ok]; rfl) next

private def escape (b : Reads c .RegularExpressionNonTerminator [p]) :
    Reads c .RegularExpressionBackslashSequence [92,p] := by
  intro env body rest finish next
  exact .call (part := input [92,p]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [92]) (ts := input [p] ++ rest) rfl (b .done)) rfl next

private def basic (c : Config) (n : NT) (ban : List (List Nat))
    (plain : ⟨[],[.call .RegularExpressionNonTerminator []],.exclude ban⟩ ∈ productions c n)
    (escaped : ⟨[],[.call .RegularExpressionBackslashSequence []],.always⟩ ∈ productions c n) :
    (s : Source) → Option (Span c n s)
  | [] => none
  | a::xs =>
    if start : a = 92 then
      match xs with
      | [] => none
      | b::ys =>
        if line : [[10],[13],[8232],[8233]].contains [b.val] = false then
          some ⟨[92,b],ys,by rw [start]; rfl,chain escaped (escape (nonTerminator line))⟩
        else none
    else if ok : ban.contains [a.val] = false then
      if line : [[10],[13],[8232],[8233]].contains [a.val] = false then
        some ⟨[a],xs,rfl,atom ban plain (nonTerminator line) ok⟩
      else none
    else none

/-- Transport the exact append derivation at replay time. A lookup
that only needs a maximal endpoint need not build the intermediate
prefixes that occur as spans in the lexical tree. -/
def extend
    (more : ⟨[],[.call n [],.call k []],.always⟩ ∈ productions c n)
    (left : Reads c n x.reverse) (right : Reads c k y) :
    Reads c n (y.reverse ++ x).reverse := by
  intro env body rest finish next
  have eq : (y.reverse ++ x).reverse = x.reverse ++ y := by simp
  rw [eq]
  exact pair more left right next

/-- Accumulate the text in reverse, so each new piece copies only its
own characters. The actual empty and append rules still build the
left-recursive derivation in source order. -/
def series (c : Config) (n k : NT)
    (empty : ⟨[],[],.always⟩ ∈ productions c n)
    (more : ⟨[],[.call n [],.call k []],.always⟩ ∈ productions c n)
    (stop : Source → Bool) (one : (s : Source) → Option (Span c k s))
    (src : Source) : Option (Span c n src) :=
  -- Each successful iteration consumes at least one code point.
  -- A structural budget avoids measuring all remaining input at
  -- every opening bracket. Exhaustion here simply declines the path.
  let rec go (budget rev rest : Source) (eq : src = rev.reverse ++ rest)
      (old : Reads c n rev.reverse) : Option (Span c n src) := do
    if stop rest then return ⟨rev.reverse,rest,eq,old⟩
    match budget with
    | [] => none
    | _::tail =>
      let piece ← one rest
      go tail (piece.part.reverse ++ rev) piece.rest
        (by rw [List.reverse_append,List.reverse_reverse,List.append_assoc,←piece.split,←eq])
        (extend more old piece.read)
  go src [] src rfl (by
    intro env body rest finish next
    exact .call (part := []) (ts := rest) empty (by simp) .done rfl next)

private def enclosed (b : Reads c .RegularExpressionClassChars x) :
    Reads c .RegularExpressionClass (91 :: (x ++ [93])) := by
  intro env body rest finish next
  refine .call (part := input (91 :: (x ++ [93]))) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  have eq : input (91 :: (x ++ [93])) ++ rest = input [91] ++ (input x ++ (input [93] ++ rest)) := by
    simp [input]
  rw [eq]
  exact .chars (ps := [91]) (ts := input x ++ (input [93] ++ rest)) rfl
    (b (.chars (ps := [93]) (ts := rest) rfl .done))

private def enclosedAt (c : Config) (s : Source) : Option (Span c .RegularExpressionClass (91 :: s)) := do
  let inside ← series c .RegularExpressionClassChars .RegularExpressionClassChar
    (.head _) (.tail _ (.head _)) (fun rest => rest.head? == some 93)
    (basic c .RegularExpressionClassChar [[93],[92]] (.head _) (.tail _ (.head _))) s
  match eq : inside.rest with
  | [] => none
  | a :: ys =>
    if last : a = 93 then
      some ⟨91 :: (inside.part ++ [93]),ys,by
        have h := inside.split
        rw [eq,last] at h
        simpa using congrArg (List.cons 91) h,enclosed inside.read⟩
    else none

private def character (c : Config) (n : NT) (ban : List (List Nat))
    (plain : ⟨[],[.call .RegularExpressionNonTerminator []],.exclude ban⟩ ∈ productions c n)
    (escaped : ⟨[],[.call .RegularExpressionBackslashSequence []],.always⟩ ∈ productions c n)
    (cls : ⟨[],[.call .RegularExpressionClass []],.always⟩ ∈ productions c n) :
    (s : Source) → Option (Span c n s)
  | [] => none
  | a::xs => do
    if h : a = 91 then
      let m ← enclosedAt c xs
      return ⟨m.part,m.rest,by rw [h];exact m.split,chain cls m.read⟩
    basic c n ban plain escaped (a::xs)

private def flag (c : Config) : (s : Source) → Option (Span c .IdentifierPartChar s)
  | [] => none
  | p::xs =>
    if h : Class.idContinue.accepts p then
      some ⟨[p],xs,rfl,chain (k := .UnicodeIDContinue) (.head _) (by
        intro env body rest finish next
        exact .call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
          (.head _) (by simp) (.char h .done) rfl next)⟩
    else if h : p = 36 then
      some ⟨[36],xs,by rw [h];rfl,by
        intro env body rest finish next
        exact .call (part := input [36]) (ts := rest) (r := ⟨[],_,.always⟩)
          (.tail _ (.head _)) (by simp) (.chars (ps := [36]) (ts := rest) rfl .done) rfl next⟩
    else none

private def literal (body : Reads c .RegularExpressionBody x)
    (flags : Reads c .RegularExpressionFlags y) :
    Reads c .RegularExpressionLiteral (47 :: (x ++ 47 :: y)) := by
  intro env rhs rest finish next
  refine .call (part := input (47 :: (x ++ 47 :: y))) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  have eq : input (47 :: (x ++ 47 :: y)) ++ rest =
      input [47] ++ (input x ++ (input [47] ++ (input y ++ rest))) := by simp [input]
  rw [eq]
  exact .chars (ps := [47]) (ts := input x ++ (input [47] ++ (input y ++ rest))) rfl
    (body (.chars (ps := [47]) (ts := input y ++ rest) rfl (flags .done)))

structure Segment (c : Config) (s : Source) where
  chunk : Source
  rest : Source
  split : s = chunk ++ rest
  boundary : Bound.stop rest = true
  read : Reads c .RegularExpressionLiteral (47::chunk)

def Segment.parse (seg : Segment c s) :
    Parse c .RegularExpressionLiteral [] (input (47::seg.chunk)) := by
  rw [←List.append_nil (input _)]
  exact seg.read .done

theorem Segment.lexical (seg : Segment c s) :
    Grammar.lexical c .RegularExpressionLiteral (47::s) seg.rest := by
  have h := readsLexical seg.read seg.rest
  rw [List.cons_append,←seg.split] at h
  exact h

/-- Read a literal prefix. The first character excludes '*', the class
grammar takes precedence inside brackets, and the flags use the complete
IdentifierPartChar production. Pattern and flag early errors are separate. -/
def scan (c : Config) (s : Source) : Option (Segment c s) := do
  let first ← character c .RegularExpressionFirstChar [[42],[92],[47],[91]]
    (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) s
  let more ← series c .RegularExpressionChars .RegularExpressionChar (.head _) (.tail _ (.head _))
    (fun rest => rest.head? == some 47)
    (character c .RegularExpressionChar [[92],[47],[91]]
      (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))) first.rest
  match endBody : more.rest with
  | [] => none
  | a :: xs =>
    if close : a = 47 then
      let flags ← series c .RegularExpressionFlags .IdentifierPartChar (.head _) (.tail _ (.head _))
        Bound.stop (flag c) xs
      if last : Bound.stop flags.rest then
        have eq : s = ((first.part ++ more.part) ++ 47 :: flags.part) ++ flags.rest := by
          have h := first.split
          rw [more.split,endBody,close,flags.split] at h
          simpa only [List.append_assoc,List.cons_append] using h
        some ⟨_,_,eq,last,literal (pair (.head _) first.read more.read) flags.read⟩
      else none
    else none

/-- The complete-token variant rejects any unconsumed suffix. -/
def parse (c : Config) (s : Source) :
    Option (Parse c .RegularExpressionLiteral [] (input (47::s))) := do
  let seg ← scan c s
  if e : seg.rest = [] then
    have eq : s = seg.chunk := by simpa [e] using seg.split
    eq.symm ▸ some seg.parse
  else none

end Ecma262.Grammar.Chart.SingleExpression.Lexer
