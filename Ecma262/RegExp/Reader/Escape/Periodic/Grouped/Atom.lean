module

public import Ecma262.RegExp.Reader.Escape.Periodic.Grouped.Decimal

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic.Grouped
open Grammar PatternGrammar Mixed Mixed.Context
open Slashes (braces numeral numeral_ok)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

abbrev bmp : Context := ⟨false,false,false,rfl⟩

def groupText (xs : Source) : Source := [40,63,58] ++ xs ++ [41]
def text (xs : Source) (n : Nat) : Source := groupText xs ++ braces (numeral n)
def modifiers : Node := basic .RegularExpressionModifiers [] []
def atomChildren (disj : Node) : List Node :=
  [.terminal (input [40,63]),modifiers,.terminal (input [58]),disj,.terminal (input [41])]
def groupAtom (xs : Source) (disj : Node) (k : Context := bmp) : Node :=
  .production .Atom (input (groupText xs)) k.env (atomChildren disj)

variable {k : Context} {xs ps : Source} {disj : Node} {s : Shape}

theorem group_repr (a : Represents k disj s) :
    Represents k (groupAtom xs disj k) (.modified [] [] s) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change 0 + [0,0,0,countLeftCapturingParensWithin disj,0].sum = 0
    rw [a.counted]; rfl
  · intro path
    change locations disj (path ++ [3]) ++ [] = []
    rw [a.free];rfl
  · intro root
    change (true && [true,true,true,early k root disj,true].all id) = true
    rw [a.valid];rfl
  · intro tree path
    obtain ⟨x,h,eq⟩ := Option.map_eq_some_iff.mp (a.meaning tree (path ++ [3]))
    unfold groupAtom atomChildren
    rw [describe,h,← eq]
    rfl

/-- The (?: ... ) spelling uses the Atom production with an empty list
of modifiers. The group itself does not add a capture or a name. -/
theorem group_read (a : Alt k xs ps) :
    ∃ atom, Builds k k.env [.call .Atom pass] (groupText xs) [atom] ∧
      Represents k atom (.modified [] [] (sequence ps)) := by
  obtain ⟨node,read,rep⟩ := a
  let d := prod k k.env .Disjunction pass xs [node]
  have body : Single k k.env .Disjunction pass xs [node] := by
    refine wrap [.call .Alternative pass] (.head _) (by decide) ?_
    rw [k.same];exact read
  have mods : Single k k.env .RegularExpressionModifiers [] [] [] :=
    wrap [] (.head _) (by decide) empty
  refine ⟨groupAtom xs d k,?_,group_repr (rep.single .Disjunction _ _ (.inr rfl))⟩
  refine through k .Atom (atomChildren d) ?_
  refine wrap rulesAtom[5].rhs (by change rulesAtom[5] ∈ rulesAtom; exact List.getElem_mem ..) (by decide) ?_
  rw [k.same]
  have prefixOps := Builds.plus (termChars [40,63]) (Builds.plus mods (termChars [58]))
  exact Builds.plus (Builds.plus prefixOps body) (termChars [41])

theorem read_quantifier (n : Nat) :
    ∃ q, Builds bmp bmp.env [.call .Quantifier []] (braces (numeral n)) [q] ∧
      Clean bmp q ∧ compileQuantifier q = some ⟨n,some n,true⟩ := quantify bmp n

end Ecma262.RegExp.Reader.Respell.Periodic.Grouped
