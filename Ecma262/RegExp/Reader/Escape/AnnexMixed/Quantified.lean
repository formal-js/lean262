module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.BuildAt

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed.Compact
open Grammar PatternGrammar
open Mixed (locations)
open Mixed.Compact (ch suffixText compactText compactShape)
open Slashes (Decimal Digit numeral numeral_ok braces)
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

abbrev atom (p : CodePoint) := prod .ExtendedAtom (ch p) (atomChildren p)
abbrev qChildren (ds : Source) (ns : List Node) := [prod .QuantifierPrefix (braces ds) [
  .terminal (input [123]),decimalNode ds ns,.terminal (input [125])]]
abbrev quant (ds : Source) (ns : List Node) := prod .Quantifier (braces ds) (qChildren ds ns)
abbrev lineTerm := prod .Term (ch 56) [atom 56]
abbrev first := prod .Alternative (ch 56) [prod .Alternative [] [],lineTerm]
abbrev suffixNode (ds : Source) (ns : List Node) := prod .Term (suffixText ds) [atom 57,quant ds ns]
abbrev both (ds : Source) (ns : List Node) := prod .Alternative (compactText ds) [first,suffixNode ds ns]
abbrev disj (ds : Source) (ns : List Node) := prod .Disjunction (compactText ds) [both ds ns]
abbrev candidate (ds : Source) (ns : List Node) := prod .Pattern (compactText ds) [disj ds ns]

variable {tail : Grammar.Stream} {ds : Source} {ns : List Node}

theorem read_first (ds : Source) :
    BuildsAt (input (suffixText ds) ++ tail) [.call .Alternative pass] (ch 56) [first] := by
  have term : Read (input (suffixText ds) ++ tail) .Term pass (ch 56) [atom 56] :=
    build rulesTerm_B[6] (List.getElem_mem ..) rfl off rfl
      (by simpa [input,suffixText,ch,Mixed.quad] using Bound.first_term (input (117 :: 50 :: 48 :: 50 :: 57 :: braces ds) ++ tail)) (atomAt (.inl rfl))
  have emp {ts} : Read ts .Alternative pass [] [] :=
    unranked [] (.head _) rfl rfl (by intro _ _ next yes;exact ⟨next,yes,rfl⟩)
  exact unranked [.call .Alternative pass,.call .Term pass] (.tail _ (.head _)) rfl rfl
    (plus emp term)

theorem read_quantifier (ok : Decimal ds) :
    ∃ ns, Clean (decimalNode ds ns) ∧ Read tail .Quantifier [] (braces ds) (qChildren ds ns) := by
  obtain ⟨ns,good,read⟩ := decimal_digits (tail := input [125] ++ tail) ok [.off .Sep] rfl
  refine ⟨ns,good,?_⟩
  have q : Read tail .QuantifierPrefix [] (braces ds)
      [.terminal (input [123]),decimalNode ds ns,.terminal (input [125])] :=
    unranked [.chars [123],.call .DecimalDigits [.off .Sep],.chars [125]]
      (by exact .tail _ (.tail _ (.tail _ (.head _)))) rfl rfl
      (plus (literal [123]) (plus read (literal [125])))
  exact unranked [.call .QuantifierPrefix []] (.head _) rfl rfl q

theorem read_suffix (read : Read tail .Quantifier [] (braces ds) (qChildren ds ns)) :
    BuildsAt tail [.call .Term pass] (suffixText ds) [suffixNode ds ns] :=
  rankedAt 5 rulesTerm_B[5] (List.getElem_mem ..) rfl off rfl rfl rfl (plus (atomAt (.inr rfl)) read)

theorem read_candidate (ds : Source) (decimal : Decimal ds) :
    ∃ ns, Clean (decimalNode ds ns) ∧
      ∃ d : Parse grammar .Pattern goal (input (compactText ds)),
        ordered d ∧ root d = candidate ds ns := by
  obtain ⟨ns,good,q⟩ := read_quantifier (tail := []) decimal
  have alt : BuildsAt [] [.call .Alternative pass] (compactText ds) [both ds ns] :=
    unranked [.call .Alternative pass,.call .Term pass] (.tail _ (.head _)) rfl rfl
      (plus (read_first ds) (read_suffix q))
  have disjunction : BuildsAt [] [.call .Disjunction pass] (compactText ds) [disj ds ns] :=
    unranked [.call .Alternative pass] (.head _) rfl rfl alt
  have pat : Read [] .Pattern goal (compactText ds) [disj ds ns] :=
    unranked [.call .Disjunction pass] (.head _) rfl rfl disjunction
  obtain ⟨d,ok,tree⟩ := pat Derivation.done True.intro
  have head {ys} (r : Parse grammar .Pattern goal ys) : r.forest = [root r] := by
    cases r with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  refine ⟨ns,good,?_⟩
  rw [← List.append_nil (input (compactText ds))]
  exact ⟨d,ok,List.singleton_inj.mp ((head d).symm.trans tree)⟩

theorem clean (h : Clean (decimalNode ds ns)) : Clean (candidate ds ns) := by
  constructor
  · change 0 + [0 + [0 + [0,0 + [0,0 + [0 + [0,countLeftCapturingParensWithin (decimalNode ds ns),0].sum].sum].sum].sum].sum].sum = 0
    rw [h.count];rfl
  · intro path
    let atDigit := locations (decimalNode ds ns) (path ++ [0] ++ [0] ++ [1] ++ [1] ++ [0] ++ [1])
    change (((((atDigit ++ []) ++ []) ++ []) ++ []) ++ []) ++ [] = []
    unfold atDigit
    rw [h.names];rfl
  · let step := fun x => false || [x].any id
    let pair := fun x => false || [false,x].any id
    change step (step (pair (pair (step (false || [false,(decimalNode ds ns).contains .GroupName,false].any id))))) = false
    rw [h.unnamed];rfl
  · intro pat
    let step := fun x => true && [x].all id
    let pair := fun x => true && [true,x].all id
    change step (step (pair (pair (step (true && [true,early pat (decimalNode ds ns),true].all id))))) = true
    rw [h.valid]
    rfl

theorem shape_eq (n : Nat) (ns : List Node) :
    shape true (candidate (numeral n) ns) = some (compactShape n) := by
  change some (Shape.sequence (.sequence .empty (.literal (some 8232)))
    (.quantified (.literal (some 8233)) (some 0) (compileQuantifier (quant (numeral n) ns)) 0)) = _
  have eq : compileQuantifier (quant (numeral n) ns) = some ⟨n,some n,true⟩ := by
    let count := numeralValue 10 (spelling (input (numeral n)))
    change some (Quantifier.mk count (some count) true) = _
    unfold count
    rw [Notation.spelling_input,(numeral_ok n).2]
  rw [eq];rfl

theorem names {node : Node} (ok : Clean node) : captureNames node = some [] := by
  have no : locatedNodes .GroupSpecifier node = [] := ok.names []
  rw [captureNames,namedGroups,no];rfl

theorem parse (n : Nat) :
    ∃ node, success true (compactText (numeral n)) false false node ∧
      Clean node ∧ shape true node = some (compactShape n) := by
  obtain ⟨ns,good,d,ok,tree⟩ := read_candidate (numeral n) (numeral_ok n).1
  have h := clean good
  have valid : validPattern true (candidate (numeral n) ns) = true := by
    let t := candidate (numeral n) ns
    have no : locatedNodes .GroupSpecifier t = [] := h.names []
    have valid : validGroupNames t = true := by simp [validGroupNames,namedGroups,no]
    change (if decide (countLeftCapturingParensWithin t < 2^32 - 1) && validGroupNames t then
      t.fold (fun node below => validPatternNode true false t (countLeftCapturingParensWithin t) node &&
        below.all id) else false) = true
    have zero : countLeftCapturingParensWithin t = 0 := h.count
    rw [valid,zero]
    exact h.valid _
  refine ⟨_,⟨_,⟨0,d,ordered_recursively d ok,tree,h.count.symm,valid⟩,?_⟩,h,shape_eq n ns⟩
  rw [h.unnamed];simp

end Ecma262.RegExp.Reader.Respell.AnnexMixed.Compact
