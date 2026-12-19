module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Bound
public import Ecma262.RegExp.Reader.Escape.Mixed.Bridge

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed.Compact
open Grammar PatternGrammar
open Mixed (quad hdigit quadNode locations)
open Slashes (Decimal Digit braces)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- A concrete suffix is part of the construction. Unrestricted
extension on the right is unsound for an unquantified first term. -/
def BuildsAt (tail : Grammar.Stream) (rhs : List Atom) (xs : Source) (nodes : List Node) : Prop :=
  ∀ ⦃body finish⦄ (next : Chart.D grammar env body tail finish), ordered next →
    ∃ d : Chart.D grammar env (rhs ++ body) (input xs ++ tail) finish,
      ordered d ∧ d.forest = nodes ++ next.forest

abbrev Read (tail : Grammar.Stream) (nt : NT) (args : List Argument) (xs : Source) (nodes : List Node) :=
  BuildsAt tail [.call nt args] xs [prod nt xs nodes]

variable {nt : NT} {args : List Argument} {xs ys : Source} {ns ms : List Node}
    {bs cs : List Atom} {tail : Grammar.Stream}

theorem plus (left : BuildsAt (input ys ++ tail) bs xs ns) (right : BuildsAt tail cs ys ms) :
    BuildsAt tail (bs ++ cs) (xs ++ ys) (ns ++ ms) := by
  intro body finish d ok
  obtain ⟨y,h,e⟩ := right d ok
  obtain ⟨x,f,g⟩ := left y h
  rw [show input (xs ++ ys) = input xs ++ input ys from List.map_append,
    List.append_assoc,List.append_assoc,List.append_assoc]
  exact ⟨x,f,by rw [g,e]⟩

theorem literal (ps : Source) : BuildsAt tail [.chars (ps.map Fin.val)] ps [.terminal (input ps)] := by
  intro body finish d good
  exact ⟨Derivation.chars (ps := ps) (ts := tail) rfl d,good,rfl⟩

theorem build (r : Rule) (mem : r ∈ productions grammar nt) (off : inactive args)
    (on : ∀ p b, (p,b) ∈ r.conditions → env p = b)
    (check : r.check.holds grammar (spelling (input xs)) = true)
    (order : firstMatch grammar (productions grammar) env nt (input xs ++ tail) r)
    (sub : BuildsAt tail r.rhs xs ns) : Read tail nt args xs ns := by
  intro body finish d ok
  obtain ⟨inside,yes,tree⟩ := sub (Derivation.done (ts := tail)) True.intro
  simp only [Derivation.forest,List.append_nil] at tree
  have adjusted : ∃ inner : Chart.D grammar (bindArgs grammar env args) r.rhs (input xs ++ tail) tail,
      ordered inner ∧ inner.forest = ns := by
    rw [binding off,← List.append_nil r.rhs]
    exact ⟨inside,yes,tree⟩
  obtain ⟨inner,valid,shown⟩ := adjusted
  refine ⟨.call (part := input xs) (ts := tail) mem (by rw [binding off];exact on) inner check d,?_,?_⟩
  · refine ⟨?_,valid,ok⟩;rw [binding off];exact order
  · simp only [Derivation.forest,shown,binding off]; rfl

theorem unranked (rhs : List Atom) (mem : ⟨[],rhs,.always⟩ ∈ productions grammar nt)
    (off : inactive args) (free : orderedChoice grammar nt = false)
    (sub : BuildsAt tail rhs xs ns) : Read tail nt args xs ns :=
  build ⟨[],rhs,.always⟩ mem off (by simp) rfl (fun bad => Bool.noConfusion (free.symm.trans bad)) sub

theorem rankedAt (i : Nat) (r : Rule) (mem : r ∈ productions grammar nt)
    (inactive : inactive args) (on : ∀ p b, (p,b) ∈ r.conditions → env p = b)
    (check : r.check.holds grammar (spelling (input xs)) = true)
    (split : productions grammar nt = (productions grammar nt).take i ++ r ::
      (productions grammar nt).drop (i+1))
    (absent : ((productions grammar nt).take i).all (Bound.absent (xs.map Fin.val)))
    (sub : BuildsAt tail r.rhs xs ns) : Read tail nt args xs ns :=
  build r mem inactive on check
    (fun _ => ⟨_,_,split,fun rule mem => Bound.exclude (List.all_eq_true.mp absent rule mem)⟩) sub

theorem hexAt (p : CodePoint) (mem : p ∈ [48,50,56,57]) :
    BuildsAt tail [.call .HexDigit []] [p] [hdigit p] := by
  change Read tail .HexDigit [] [p] _
  refine unranked [.chars [p.val]] ?_ rfl rfl (literal [p])
  change _ ∈ rulesHexDigit
  simp at mem
  rcases mem with rfl|rfl|rfl|rfl <;> decide

theorem quadAt {p : CodePoint} (h : p = 56 ∨ p = 57) :
    BuildsAt tail [.call .Hex4Digits []] (quad p) [quadNode p] := by
  change Read tail .Hex4Digits [] (quad p) _
  apply unranked _ (.head _) rfl rfl
  exact plus (hexAt 50 (by decide)) (plus (hexAt 48 (by decide))
    (plus (hexAt 50 (by decide)) (hexAt p (by rcases h with rfl|rfl <;> decide))))

def atomChildren (p : CodePoint) :=
  escChildren (117 :: quad p) [prod .RegExpUnicodeEscapeSequence (117 :: quad p) (uniChildren p)]

theorem atomAt {p : CodePoint} (h : p = 56 ∨ p = 57) :
    Read tail .ExtendedAtom named (92 :: 117 :: quad p) (atomChildren p) := by
  have u : Read tail .RegExpUnicodeEscapeSequence single (117 :: quad p) (uniChildren p) :=
    rankedAt 4 rulesRegExpUnicodeEscapeSequence[4] (List.getElem_mem ..) rfl off rfl rfl rfl
      (plus (literal [117]) (quadAt h))
  have c : Read tail .CharacterEscape charArgs (117 :: quad p)
      [prod .RegExpUnicodeEscapeSequence (117 :: quad p) (uniChildren p)] :=
    rankedAt 4 rulesCharacterEscape_B[4] (List.getElem_mem ..) rfl noConditions rfl rfl rfl u
  have a : Read tail .AtomEscape atomArgs (117 :: quad p)
      [prod .CharacterEscape (117 :: quad p) [prod .RegExpUnicodeEscapeSequence (117 :: quad p) (uniChildren p)]] :=
    rankedAt 3 rulesAtomEscape_B[3] (List.getElem_mem ..) rfl noConditions rfl rfl rfl c
  exact rankedAt 1 rulesExtendedAtom[1] (List.getElem_mem ..) rfl noConditions rfl rfl rfl
    (plus (literal [92]) a)

structure Clean (n : Node) : Prop where
  count : countLeftCapturingParensWithin n = 0
  names : ∀ path, locations n path = []
  unnamed : n.contains .GroupName = false
  valid : ∀ root, early root n = true

theorem decimalDigit {p} (h : Digit p) :
    Read tail .DecimalDigit [] [p] [.terminal (input [p])] := by
  refine unranked [.chars [p.val]] ?_ rfl rfl (literal [p])
  change _ ∈ rulesDecimalDigit
  simp [rulesDecimalDigit]
  unfold Digit at h
  omega

abbrev decimalNode (ds : Source) (ns : List Node) := prod .DecimalDigits ds ns

theorem decimal_digits {ds} (ok : Decimal ds) (a : List Argument) (da : inactive a) :
    ∃ ns, Clean (decimalNode ds ns) ∧ Read tail .DecimalDigits a ds ns := by
  induction ok generalizing a tail with
  | @one p h =>
    refine ⟨[prod .DecimalDigit [p] [.terminal (input [p])]],⟨rfl,fun _ => rfl,rfl,fun _ => rfl⟩,?_⟩
    exact unranked [.call .DecimalDigit []] (.head _) da rfl (decimalDigit h)
  | @more ds p _ h ih =>
    obtain ⟨cs,good,read⟩ := ih (tail := input [p] ++ tail) [.pass .Sep] rfl
    let left := decimalNode ds cs
    refine ⟨[left,prod .DecimalDigit [p] [.terminal (input [p])]],⟨?_,?_,?_,?_⟩,?_⟩
    · change 0 + [countLeftCapturingParensWithin left,0].sum = 0
      rw [show countLeftCapturingParensWithin left = 0 from good.count];rfl
    · intro path
      change locations left (path ++ [0]) ++ [] = []
      rw [show locations left _ = [] from good.names _];rfl
    · change (false || [left.contains .GroupName,false].any id) = false
      rw [show left.contains .GroupName = false from good.unnamed];rfl
    · intro root
      change (true && [early root left,true].all id) = true
      rw [show early root left = true from good.valid _];rfl
    · exact unranked [.call .DecimalDigits [.pass .Sep],.call .DecimalDigit []]
        (.tail _ (.head _)) da rfl (plus read (decimalDigit h))

end Ecma262.RegExp.Reader.Respell.AnnexMixed.Compact
