module

public import Ecma262.RegExp.Reader.Escape.Periodic.Grouped.Priority
public import Ecma262.RegExp.Reader.Escape.Periodic.Base

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic.Grouped.Legacy
open Grammar PatternGrammar AnnexMixed AnnexMixed.Compact
open Mixed (locations)
open Mixed.Compact (ch)
open Slashes (numeral numeral_ok braces)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev body := ch 56 ++ ch 57
abbrev inside := prod .Alternative body [Compact.first,prod .Term (ch 57) [atom 57]]
abbrev inner := prod .Disjunction body [inside]
abbrev groupText : Source := [40,63,58] ++ body ++ [41]
abbrev groupChildren := [Node.terminal (input [40,63]),prod .RegularExpressionModifiers [] [],
  .terminal (input [58]),inner,.terminal (input [41])]
abbrev group := prod .ExtendedAtom groupText groupChildren
abbrev repeated (n : Nat) (ns : List Node) := prod .Term (pairPoints n) [group,quant (numeral n) ns]
abbrev choice (n : Nat) (ns : List Node) :=
  prod .Alternative (pairPoints n) [prod .Alternative [] [],repeated n ns]
abbrev outer (n : Nat) (ns : List Node) := prod .Disjunction (pairPoints n) [choice n ns]
abbrev tree (n : Nat) (ns : List Node) := prod .Pattern (pairPoints n) [outer n ns]

variable {tail : Grammar.Stream} {n : Nat} {ns : List Node}

private theorem empty_read : BuildsAt tail [] [] [] := by
  intro _ _ next yes;exact ⟨next,yes,rfl⟩

private theorem empty_alt_read : Read tail .Alternative pass [] [] :=
  Compact.unranked [] (.head _) rfl rfl empty_read

private theorem body_read : Read (input [41] ++ tail) .Disjunction assertArgs body [inside] := by
  let after := input [41] ++ tail
  let rest := input (ch 57) ++ after
  have fst : Read rest .Term pass (ch 56) [atom 56] :=
    build rulesTerm_B[6] (List.getElem_mem ..) rfl off rfl
      (Bound.first_term (input [117,50,48,50,57] ++ after)) (atomAt (.inl rfl))
  have one : BuildsAt rest [.call .Alternative pass] (ch 56) [Compact.first] :=
    Compact.unranked [.call .Alternative pass,.call .Term pass] (.tail _ (.head _)) rfl rfl
      (plus empty_alt_read fst)
  have snd : Read after .Term pass (ch 57) [atom 57] :=
    build rulesTerm_B[6] (List.getElem_mem ..) rfl off rfl
      (second_term tail) (atomAt (.inr rfl))
  have both : BuildsAt after [.call .Alternative pass] body [inside] :=
    Compact.unranked [.call .Alternative pass,.call .Term pass] (.tail _ (.head _)) rfl rfl
      (plus one snd)
  exact Compact.unranked [.call .Alternative pass] (.head _) rfl rfl both

theorem group_read : Read tail .ExtendedAtom named groupText groupChildren := by
  have mods {ts} : Read ts .RegularExpressionModifiers [] [] [] :=
    Compact.unranked [] (.head _) rfl rfl empty_read
  exact build rulesExtendedAtom[5] (List.getElem_mem ..) rfl noConditions rfl
    (group_first (input [92,117,50,48,50,56,92,117,50,48,50,57,41] ++ tail))
    (plus (Compact.literal [40,63]) (plus mods (plus (Compact.literal [58]) (plus body_read (Compact.literal [41])))))

theorem read_pair (n : Nat) :
    ∃ ns, Clean (decimalNode (numeral n) ns) ∧
      ∃ d : Parse grammar .Pattern goal (input (pairPoints n)), ordered d ∧ root d = tree n ns := by
  obtain ⟨ns,valid,q⟩ := Compact.read_quantifier (tail := []) (numeral_ok n).1
  have term : Read [] .Term pass (pairPoints n) [group,quant (numeral n) ns] :=
    build rulesTerm_B[5] (List.getElem_mem ..) rfl off rfl
      (term_first (input (body ++ [41] ++ braces (numeral n)) ++ [])) (plus group_read q)
  have alt : BuildsAt [] [.call .Alternative pass] (pairPoints n) [choice n ns] :=
    Compact.unranked [.call .Alternative pass,.call .Term pass] (.tail _ (.head _)) rfl rfl
      (plus empty_alt_read term)
  have disj : Read [] .Disjunction pass (pairPoints n) [choice n ns] :=
    Compact.unranked [.call .Alternative pass] (.head _) rfl rfl alt
  have pat : Read [] .Pattern goal (pairPoints n) [outer n ns] :=
    Compact.unranked [.call .Disjunction pass] (.head _) rfl rfl disj
  obtain ⟨d,ok,forest⟩ := pat Derivation.done True.intro
  have head {ys} (r : Parse grammar .Pattern goal ys) : r.forest = [root r] := by
    cases r with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  refine ⟨ns,valid,?_⟩
  rw [← List.append_nil (input (pairPoints n))]
  exact ⟨d,ok,List.singleton_inj.mp ((head d).symm.trans forest)⟩

private theorem no_group_names (x q : Node) (xs : Source)
    (free : ∀ here, locations x here = []) (quantNames : ∀ here, locations q here = [])
    (path : List Nat) :
    locations (prod .Pattern xs [prod .Disjunction xs [prod .Alternative xs
      [prod .Alternative [] [],prod .Term xs [x,q]]]]) path = [] := by
  let p := path ++ [0] ++ [0] ++ [1]
  change (((locations x (p ++ [0]) ++ (locations q (p ++ [1]) ++ [])) ++ []) ++ []) ++ [] = []
  rw [free,quantNames];rfl

theorem clean_pair (h : Clean (decimalNode (numeral n) ns)) : Clean (tree n ns) := by
  let digits := decimalNode (numeral n) ns
  constructor
  · change 0 + [0 + [0 + [0,0 + [0,0 + [0 + [0,countLeftCapturingParensWithin digits,0].sum].sum].sum].sum].sum].sum = 0
    rw [show countLeftCapturingParensWithin digits = 0 from h.count];rfl
  · intro path
    let q := quant (numeral n) ns
    have g (here : List Nat) : locations group here = [] := rfl
    have quantNames (here : List Nat) : locations q here = [] := by
      change (locations digits (here ++ [0] ++ [1]) ++ []) ++ [] = []
      rw [show locations digits _ = [] from h.names _];rfl
    exact no_group_names group q (pairPoints n) g quantNames path
  · let step := fun x => false || [x].any id
    let pair := fun x => false || [false,x].any id
    change step (step (pair (pair (step (false || [false,digits.contains .GroupName,false].any id))))) = false
    rw [show digits.contains .GroupName = false from h.unnamed];rfl
  · intro pat
    let step := fun x => true && [x].all id
    let pair := fun x => true && [true,x].all id
    change step (step (pair (pair (step (true && [true,early pat digits,true].all id))))) = true
    rw [show early pat digits = true from h.valid pat]
    rfl

theorem shape_pair (n : Nat) (ns : List Node) :
    shape true (tree n ns) = some (.sequence .empty
      (.quantified (.modified [] [] (Mixed.sequence [8232,8233])) (some 0) (some ⟨n,some n,true⟩) 0)) := by
  let count := numeralValue 10 (spelling (input (numeral n)))
  change some (Shape.sequence .empty (.quantified (.modified [] [] (Mixed.sequence [8232,8233]))
    (some 0) (some ⟨count,some count,true⟩) 0)) = _
  unfold count
  rw [Notation.spelling_input,(numeral_ok n).2]

/-- The BMP Annex B first pass contains no GroupName, so no second
parse with named capture groups enabled is taken. -/
theorem parse (n : Nat) :
    ∃ node, ParsePattern true (pairPoints n) false false (some node) ∧
      countLeftCapturingParensWithin node = 0 ∧ captureNames node = some [] ∧
      shape true node = some (.sequence .empty
        (.quantified (.modified [] [] (Mixed.sequence [8232,8233])) (some 0) (some ⟨n,some n,true⟩) 0)) := by
  obtain ⟨ns,decimal,d,order,eq⟩ := read_pair n
  have clean := clean_pair decimal
  have valid : validPattern true (tree n ns) = true := by
    let t := tree n ns
    have no : locatedNodes .GroupSpecifier t = [] := clean.names []
    have names : validGroupNames t = true := by simp [validGroupNames,namedGroups,no]
    change (if decide (countLeftCapturingParensWithin t < 2^32 - 1) && validGroupNames t then
      t.fold (fun node below => validPatternNode true false t (countLeftCapturingParensWithin t) node &&
        below.all id) else false) = true
    rw [names,show countLeftCapturingParensWithin t = 0 from clean.count]
    exact clean.valid _
  refine ⟨_,⟨_,⟨0,d,ordered_recursively d order,eq,clean.count.symm,valid⟩,?_⟩,
    clean.count,Compact.names clean,shape_pair n ns⟩
  rw [clean.unnamed];simp

end Ecma262.RegExp.Reader.Respell.Periodic.Grouped.Legacy
