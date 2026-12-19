module

public import Ecma262.RegExp.Reader.Escape.Literal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Printable
open Grammar

/-- Left-recursive lists with a single empty alternative. -/
inductive Sequence (piece : Source → Prop) : Source → Prop
  | nil : Sequence piece []
  | snoc {xs x} : Sequence piece xs → piece x → Sequence piece (xs ++ x)

abbrev NonTerminator (p : CodePoint) := p.val ∉ [10,13,8232,8233]

inductive ClassPiece : Source → Prop
  | plain (p : CodePoint) : NonTerminator p → p.val ∉ [93,92] → ClassPiece [p]
  | escaped (p : CodePoint) : NonTerminator p → ClassPiece [92,p]

/-- The lexical class is flat, even for /v. A right square bracket
outside a class is permitted here. Pattern syntax is checked separately. -/
inductive Piece (first : Bool) : Source → Prop
  | plain (p : CodePoint) : NonTerminator p →
      p.val ∉ [92,47,91] → (first = true → p.val ≠ 42) → Piece first [p]
  | escaped (p : CodePoint) : NonTerminator p → Piece first [92,p]
  | bracket {xs} : Sequence ClassPiece xs → Piece first (91 :: (xs ++ [93]))

def Body (s : Source) := ∃ x xs, s = x ++ xs ∧ Piece true x ∧ Sequence (Piece false) xs

private abbrev Reads (nt : NT) (xs : Source) :=
  Nonempty (∀ {env body rest finish}, Chart.D {} env body rest finish →
    Chart.D {} env (.call nt [] :: body) (input xs ++ rest) finish)

private theorem nonTerm (ok : NonTerminator p) : Reads .RegularExpressionNonTerminator [p] := by
  refine ⟨?_⟩
  intro env body rest finish next
  refine Derivation.call (part := input [p]) (ts := rest)
    (r := ⟨[],_,.exclude [[10],[13],[8232],[8233]]⟩) (.head _) (by simp) ?_ ?_ next
  · exact Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.char rfl .done) rfl .done
  · simpa [Condition.holds,spelling,input,NonTerminator] using ok

private theorem plain {p : CodePoint} {nt : NT} (ex : List (List Nat))
    (rule : ⟨[],[.call .RegularExpressionNonTerminator []],.exclude ex⟩ ∈ productions {} nt)
    (ok : NonTerminator p) (safe : [p.val] ∉ ex) : Reads nt [p] := by
  obtain ⟨read⟩ := nonTerm ok
  refine ⟨?_⟩
  intro env body rest finish next
  exact Derivation.call (part := input [p]) (ts := rest) rule (by simp) (read .done)
    (by simpa [Condition.holds,spelling,input] using safe) next

private theorem escape {p : CodePoint} {nt : NT}
    (rule : ⟨[],[.call .RegularExpressionBackslashSequence []],.always⟩ ∈ productions {} nt)
    (ok : NonTerminator p) : Reads nt [92,p] := by
  obtain ⟨read⟩ := nonTerm ok
  refine ⟨?_⟩
  intro env body rest finish next
  refine Derivation.call (part := input [92,p]) (ts := rest) rule (by simp) ?_ rfl next
  exact Derivation.call (part := input [92,p]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [92]) (ts := input [p] ++ rest) rfl (read .done)) rfl .done

private theorem readSeq {pred : Source → Prop} {xs : Source} {nt atom : NT}
    (base : ⟨[],[],.always⟩ ∈ productions {} nt)
    (step : ⟨[],[.call nt [],.call atom []],.always⟩ ∈ productions {} nt)
    (reads : ∀ {x}, pred x → Reads atom x) (seq : Sequence pred xs) : Reads nt xs := by
  induction seq with
  | nil =>
    refine ⟨?_⟩
    intro env body rest finish next
    exact Derivation.call (part := []) (ts := rest) base (by simp) .done rfl next
  | @snoc xs x _ last ih =>
    obtain ⟨before⟩ := ih
    obtain ⟨after⟩ := reads last
    refine ⟨?_⟩
    intro env body rest finish next
    refine Derivation.call (part := input (xs ++ x)) (ts := rest) step (by simp) ?_ rfl next
    rw [show input (xs ++ x) = input xs ++ input x from List.map_append,List.append_assoc]
    exact before (after .done)

private theorem readClassPiece (h : ClassPiece x) : Reads .RegularExpressionClassChar x := by
  cases h with
  | plain p ok safe => exact plain [[93],[92]] (.head _) ok (by simpa using safe)
  | escaped p ok => exact escape (.tail _ (.head _)) ok

private theorem bracket {nt : NT}
    (rule : ⟨[],[.call .RegularExpressionClass []],.always⟩ ∈ productions {} nt)
    (xs : Source) (ok : Sequence ClassPiece xs) : Reads nt (91 :: (xs ++ [93])) := by
  obtain ⟨read⟩ := readSeq (nt := .RegularExpressionClassChars) (.head _) (.tail _ (.head _))
    readClassPiece ok
  refine ⟨?_⟩
  intro env body rest finish next
  refine Derivation.call (part := input (91 :: (xs ++ [93]))) (ts := rest) rule (by simp) ?_ rfl next
  refine Derivation.call (part := input (91 :: (xs ++ [93]))) (ts := rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  change Chart.D _ _ _ (input [91] ++ (input (xs ++ [93]) ++ rest)) _
  rw [show input (xs ++ [93]) = input xs ++ input [93] from List.map_append,List.append_assoc]
  exact .chars (ps := [91]) (ts := input xs ++ (input [93] ++ rest)) rfl
    (read (.chars (ps := [93]) (ts := rest) rfl .done))

private theorem firstPiece (h : Piece true x) : Reads .RegularExpressionFirstChar x := by
  cases h with
  | plain p ok safe start =>
    exact plain [[42],[92],[47],[91]] (.head _) ok (by simp at safe ⊢; exact ⟨start rfl,safe⟩)
  | escaped p ok => exact escape (.tail _ (.head _)) ok
  | bracket all => exact bracket (.tail _ (.tail _ (.head _))) _ all

private theorem nextPiece (h : Piece false x) : Reads .RegularExpressionChar x := by
  cases h with
  | plain p ok safe _ => exact plain [[92],[47],[91]] (.head _) ok (by simpa using safe)
  | escaped p ok => exact escape (.tail _ (.head _)) ok
  | bracket all => exact bracket (.tail _ (.tail _ (.head _))) _ all

private def Flag (x : Source) : Prop := ∃ p : CodePoint, x = [p] ∧ p ∈ [100,103,105,109,115,117,118,121]

private theorem flagPiece (h : Flag x) : Reads .IdentifierPartChar x := by
  obtain ⟨p,rfl,mem⟩ := h
  refine ⟨?_⟩
  intro env body rest finish next
  refine Derivation.call (part := input [p]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := input [p]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.char ?_ .done) rfl .done
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem flagSeq {xs : Source} (all : xs.all [100,103,105,109,115,117,118,121].contains = true) :
    Sequence Flag xs := by
  suffices add : ∀ before, Sequence Flag before → Sequence Flag (before ++ xs) from add [] .nil
  induction xs with
  | nil => simp
  | cons p ps ih =>
    intro before built
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
    simpa using ih tail (before ++ [p]) (.snoc built ⟨p,rfl,List.contains_iff_mem.mp head⟩)



private theorem oneForest {env nt part rest} (d : Chart.D {} env [.call nt []] (part ++ rest) rest) :
    ∃ ns, d.forest = [.production nt part (bindArgs {} env []) ns] := by
  generalize eq : part ++ rest = ts at d
  cases d with
  | call _ _ _ _ next =>
    cases next
    rw [List.append_cancel_right eq]
    exact ⟨_,rfl⟩

private theorem parsed {b f : Source} (ok : Body b) (valid : literalFlagsValid f = true) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (input ([47] ++ b ++ [47] ++ f)),
      literalText (root d) = some (b,f) := by
  obtain ⟨x,xs,eq,h,seq⟩ := ok
  have ne : b ≠ [] := by
    cases h <;> simp [eq]
  obtain ⟨first⟩ := firstPiece h
  obtain ⟨more⟩ := readSeq (nt := .RegularExpressionChars) (.head _) (.tail _ (.head _)) nextPiece seq
  obtain ⟨flags⟩ := readSeq (nt := .RegularExpressionFlags) (.head _) (.tail _ (.head _))
    flagPiece (flagSeq (Bool.and_eq_true_iff.mp valid).1)
  let env := bindArgs {} (fun _ => false) []
  let tail := input [47] ++ (input f ++ [])
  have bodyRead : Nonempty (Chart.D {} (bindArgs {} env [])
      [.call .RegularExpressionFirstChar [],.call .RegularExpressionChars []] (input b ++ tail) tail) := by
    rw [eq,show input (x ++ xs) = input x ++ input xs from List.map_append,List.append_assoc]
    exact ⟨first (more .done)⟩
  obtain ⟨bd⟩ := bodyRead
  let fd : Chart.D {} env [.call .RegularExpressionFlags []] (input f ++ []) [] := flags .done
  obtain ⟨ns,fs⟩ := oneForest fd
  have stream : input ([47] ++ b ++ [47] ++ f) = input [47] ++ (input b ++ tail) := by
    simp [input,tail]
  rw [stream,← List.append_nil (input [47] ++ (input b ++ tail))]
  let tok := input [47] ++ (input b ++ tail)
  let rhs := [Atom.chars [47],.call .RegularExpressionBody [],.chars [47],.call .RegularExpressionFlags []]
  let sub : Chart.D {} env rhs tok [] :=
    .chars (ps := [47]) (ts := input b ++ tail) rfl
      (.call (part := input b) (ts := tail) (r := ⟨[],_,.always⟩) (.head _) (by simp)
        bd rfl (.chars (ps := [47]) (ts := input f ++ []) rfl fd))
  have positioned : ∃ other : Chart.D {} env rhs (tok ++ []) [], other.forest = sub.forest := by
    rw [List.append_nil]
    exact ⟨sub,rfl⟩
  obtain ⟨other,e⟩ := positioned
  let d : Parse {} .RegularExpressionLiteral [] (tok ++ []) :=
    .call (part := tok) (ts := []) (r := ⟨[],rhs,.always⟩) (.head _) (by simp) other rfl .done
  have tree : root d = .production .RegularExpressionLiteral (tok ++ []) env other.forest := by rfl
  refine ⟨d,?_⟩
  rw [tree,e,List.append_nil]
  simp only [sub,Derivation.forest,fs,show tok = _ from stream.symm,literalText,lexicalLiteralText,Ecma262.Grammar.sourceText_input]
  simp [ne,guard]

theorem lexical {s flags : JSString}
    (body : Body (UTF16.stringToCodePoints s)) (valid : validFlags flags = true) :
    Escape.literal s flags := by
  obtain ⟨d,ok⟩ := parsed body (flag_compatibility valid).1
  exact ⟨d,by simp [bodyText,ok],by simp [flagText,ok]⟩


/-- Ordinary characters can include lone surrogates, supplementary
characters, parentheses, modifiers, and quantifiers in the tail. -/
theorem ordinary (p : CodePoint) (xs : Source) (first : p.val ≠ 42)
    (safe : ∀ q ∈ p :: xs, q.val ∉ [10,13,8232,8233,92,47,91]) :
    Body (p :: xs) := by
  have each : ∀ q ∈ p :: xs, NonTerminator q ∧ q.val ∉ [92,47,91] := by
    intro q mem
    have := safe q mem
    simp [NonTerminator] at *
    grind
  refine ⟨[p],xs,rfl,.plain p (each p (.head _)).1 (each p (.head _)).2 (fun _ => first),?_⟩
  suffices aux : ∀ ys, (∀ q ∈ ys, NonTerminator q ∧ q.val ∉ [92,47,91]) →
      ∀ prior, Sequence (Piece false) prior → Sequence (Piece false) (prior ++ ys) from
    aux xs (fun q mem => each q (.tail _ mem)) [] .nil
  intro ys
  induction ys with
  | nil => simp
  | cons q qs ih =>
    intro all prior seq
    obtain ⟨ok,legal⟩ := all q (.head _)
    simpa using ih (fun r hr => all r (.tail _ hr)) (prior ++ [q])
      (.snoc seq (.plain q ok legal (by simp)))

theorem empty_group : Body (UTF16.stringToCodePoints emptyGroup) := by
  apply ordinary 40 [63,58,41] (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

end Ecma262.RegExp.Reader.Respell.Printable
