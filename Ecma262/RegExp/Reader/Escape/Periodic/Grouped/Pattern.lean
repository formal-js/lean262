module

public import Ecma262.RegExp.Reader.Escape.Periodic.Grouped.Atom

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic.Grouped
open Grammar PatternGrammar Mixed Mixed.Context
open Slashes (braces numeral)
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def blank (k : Context := bmp) : Node := Node.production .Alternative [] k.env []
def pat (xs : Source) (n : Nat) (atom q : Node) (k : Context := bmp) : Node :=
  let ts := input (text xs n)
  let term := Node.production .Term ts k.env [atom,q]
  let alt := Node.production .Alternative ts k.env [blank k,term]
  let disj := Node.production .Disjunction ts k.env [alt]
  .production .Pattern ts k.env [disj]

variable {k : Context} {xs : Source} {n : Nat} {s : Shape} {atom q : Node}

theorem read_pattern (a : Builds k k.env [.call .Atom pass] (groupText xs) [atom])
    (b : Builds k k.env [.call .Quantifier []] (braces (numeral n)) [q]) :
    ∃ d : Parse k.cfg .Pattern k.flags (input (text xs n)),
      ordered d ∧ root d = pat xs n atom q k := by
  let ts := input (text xs n)
  let t := Node.production .Term ts k.env [atom,q]
  let alt := Node.production .Alternative ts k.env [blank k,t]
  let disj := Node.production .Disjunction ts k.env [alt]
  have first : Builds k k.env [.call .Alternative pass] [] [blank k] := by
    refine through k .Alternative [] ?_
    exact wrap [] (.head _) (by decide) empty
  have term : Builds k k.env [.call .Term pass] (text xs n) [t] := by
    refine through k .Term [atom,q] ?_
    refine wrap [.call .Atom pass,.call .Quantifier []] (by rw [k.term_rules];exact .tail _ (.tail _ (.head _))) (by decide) ?_
    rw [k.same]
    exact Builds.plus a b
  have alternative : Builds k k.env [.call .Alternative pass] (text xs n) [alt] := by
    refine through k .Alternative [blank k,t] ?_
    refine wrap [.call .Alternative pass,.call .Term pass] (.tail _ (.head _)) (by decide) ?_
    rw [k.same]
    exact Builds.plus first term
  have disjunction : Builds k k.env [.call .Disjunction pass] (text xs n) [disj] := by
    refine through k .Disjunction [alt] ?_
    refine wrap [.call .Alternative pass] (.head _) (by decide) ?_
    rw [k.same]
    exact alternative
  have pattern : Single k baseEnv .Pattern k.flags (text xs n) [disj] :=
    wrap [.call .Disjunction pass] (.head _) (by decide) disjunction
  obtain ⟨d,ok,tree⟩ := pattern (Derivation.done (ts := [])) True.intro
  have head {ys} (r : Parse k.cfg .Pattern k.flags ys) : r.forest = [root r] := by
    cases r with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  rw [← List.append_nil (input (text xs n))]
  exact ⟨d,ok,List.singleton_inj.mp ((head d).symm.trans tree)⟩

theorem clean_pattern (a : Clean k atom) (b : Clean k q) :
    Clean k (pat xs n atom q k) := by
  refine ⟨?_,?_,?_⟩
  · change 0 + [0 + [0 + [0,0 + [countLeftCapturingParensWithin atom,
      countLeftCapturingParensWithin q].sum].sum].sum].sum = 0
    rw [a.counted,b.counted];rfl
  · intro path
    let p := path ++ [0] ++ [0] ++ [1]
    change (((locations atom (p ++ [0]) ++ (locations q (p ++ [1]) ++ [])) ++ []) ++ []) ++ [] = []
    rw [a.free,b.free];rfl
  · intro root
    let step := fun v => true && [v].all id
    change step (step (true && [true,true && [early k root atom,early k root q].all id].all id)) = true
    rw [a.valid,b.valid];rfl

theorem valid_pattern (a : Clean k (pat xs n atom q k)) : validPattern k.annex (pat xs n atom q k) = true := by
  let t := pat xs n atom q k
  have noneFound : locatedNodes .GroupSpecifier t = [] := a.free []
  have names : validGroupNames t = true := by simp [validGroupNames,namedGroups,noneFound]
  change (if decide (countLeftCapturingParensWithin t < 2^32 - 1) && validGroupNames t then
    t.fold (fun node below => validPatternNode k.annex (k.env .UnicodeSetsMode) t (countLeftCapturingParensWithin t) node &&
      below.all id) else false) = true
  have mode : k.env .UnicodeSetsMode = k.sets := by
    obtain ⟨a,u,v,h⟩ := k
    cases u <;> cases v <;> rfl
  rw [names,show countLeftCapturingParensWithin t = 0 from a.counted,mode]
  exact a.valid _

theorem pattern_shape (a : Represents k atom s)
    (compiled : compileQuantifier q = some ⟨n,some n,true⟩) :
    shape k.annex (pat xs n atom q k) = some (.sequence .empty
      (.quantified s (some 0) (some ⟨n,some n,true⟩) 0)) := by
  let t := pat xs n atom q k
  obtain ⟨v,read,meaning⟩ := Option.map_eq_some_iff.mp (a.meaning t [0,0,1,0])
  have start : countLeftCapturingParensBefore t [0,0,1] = some 0 := rfl
  change describe t k.annex atom ([] ++ [0] ++ [0] ++ [1] ++ [0]) = some v at read
  change (describe t k.annex (pat xs n atom q k) []).map Subtype.val = _
  unfold pat blank
  simp only [describe,Option.bind_eq_bind,Option.bind,read]
  change some (Shape.sequence .empty (.quantified v.val (countLeftCapturingParensBefore t [0,0,1])
    (compileQuantifier q) (countLeftCapturingParensWithin atom))) = _
  rw [meaning,start,compiled,a.counted]

end Ecma262.RegExp.Reader.Respell.Periodic.Grouped
