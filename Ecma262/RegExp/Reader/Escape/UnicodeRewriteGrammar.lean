module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteAlign

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed Respell.Mixed.Context
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev cfgN (k : Context) (n : Nat) := config k.annex k.unicode true n

/-- A grammar fragment checked with the enclosing capture count and
the recursive priority of the draft. -/
def DerivesAt (k : Context) (n : Nat) (ρ : Env) (rhs : List Atom)
    (ts rest : Grammar.Stream) (ns : List Node) :=
  ∃ d : Chart.D (cfgN k n) ρ rhs ts rest, recursivelyOrdered d ∧ d.forest = ns

variable {k : Context} {n : Nat} {x x' y : Node} {ts rest : Grammar.Stream}
    {body : List Atom} {ns : List Node} {xs ys : Source}

private theorem stitch (a : DerivesAt k n k.env [.call .Alternative pass] ts rest [x])
    (b : DerivesAt k n k.env body rest [] ns) :
    DerivesAt k n k.env (.call .Alternative pass :: body) ts [] (x :: ns) := by
  obtain ⟨d,p,f⟩ := a
  obtain ⟨e,q,g⟩ := b
  cases d with
  | call mem on sub check next =>
    cases next
    simp only [Derivation.forest,List.cons.injEq] at f
    refine ⟨.call mem on sub check e,⟨p.1,p.2.1,q⟩,?_⟩
    rw [Derivation.forest,g,f.1]

theorem prepend (a : Builds k k.env [.call .Alternative pass] xs [x])
    (b : DerivesAt k n k.env body rest [] ns) :
    DerivesAt k n k.env (.call .Alternative pass :: body) (input xs ++ rest) [] (x :: ns) := by
  obtain ⟨d,o,f⟩ := a (.done (ts := rest)) trivial
  obtain ⟨e,h,g⟩ := Count.ordered_shift k.main n d o
  exact stitch ⟨e,ordered_recursively _ h,g.trans f⟩ b

abbrev row : List Atom := [.call .Alternative pass,.chars [124],.call .Disjunction pass]

theorem disj (a : Builds k k.env [.call .Alternative pass] xs [x])
    (b : DerivesAt k n k.env [.call .Disjunction pass] (input ys) [] [y]) :
    DerivesAt k n k.env row (input (xs ++ 124 :: ys)) [] [x,.terminal (input [124]),y] := by
  rw [show input (xs ++ 124 :: ys) = input xs ++ input (124 :: ys) from List.map_append]
  apply prepend a
  obtain ⟨d,p,f⟩ := b
  exact ⟨.chars (ps := [124]) (ts := input ys) rfl d,p,congrArg (List.cons (Node.terminal (input [124]))) f⟩

theorem wrap_body (a : DerivesAt k n k.env row ts [] ns) :
    DerivesAt k n k.env [.call .Disjunction pass] ts [] [.production .Disjunction ts k.env ns] := by
  have env : bindArgs (cfgN k n) k.env pass = k.env := k.same
  suffices h : DerivesAt k n k.env [.call .Disjunction pass] (ts ++ []) []
      [.production .Disjunction ts (bindArgs (cfgN k n) k.env pass) ns] by simpa [env] using h
  have adjust : DerivesAt k n (bindArgs (cfgN k n) k.env pass) row (ts ++ []) [] ns := by
    rwa [env,List.append_nil]
  obtain ⟨d,p,f⟩ := adjust
  refine ⟨.call (r := ⟨[],row,.always⟩) (part := ts) (ts := []) (.tail _ (.head _)) (by simp)
    d rfl .done,?_,?_⟩
  · simp only [recursivelyOrdered,Priority.obeys]
    exact ⟨by simp [orderedChoice],p,trivial⟩
  · exact congrArg (fun ns' => [Node.production .Disjunction ts (bindArgs (cfgN k n) k.env pass) ns']) f

theorem wrap_pattern (a : DerivesAt k n k.env [.call .Disjunction pass] ts [] [y]) :
    ∃ d : Parse (cfgN k n) .Pattern k.flags ts, recursivelyOrdered d ∧
      root d = .production .Pattern ts k.env [y] := by
  suffices h : ∃ d : Parse (cfgN k n) .Pattern k.flags (ts ++ []), recursivelyOrdered d ∧
      root d = .production .Pattern ts k.env [y] by rw [List.append_nil] at h;exact h
  rw [← List.append_nil ts] at a
  obtain ⟨d,p,f⟩ := a
  refine ⟨.call (r := ⟨[],[.call .Disjunction pass],.always⟩) (part := ts) (ts := [])
    (.head _) (by simp) d rfl .done,?_,?_⟩
  · simp only [recursivelyOrdered,Priority.obeys]
    exact ⟨by simp [orderedChoice],p,trivial⟩
  · apply List.singleton_inj.mp
    rw [← root_forest]
    exact congrArg (fun xs => [Node.production .Pattern ts k.env xs]) f

theorem rebuild (a : Builds k k.env [.call .Alternative pass] xs [x'])
    (b : DerivesAt k n k.env [.call .Disjunction pass] (input ys) [] [y])
    (old : validPattern k.annex (branch ts k.env x y))
    (num : n = countLeftCapturingParensWithin (branch ts k.env x y)) (h : Rewrite k x x') :
    accepted k.annex k.unicode k.sets true (xs ++ 124 :: ys)
      (branch (input (xs ++ 124 :: ys)) k.env x' y) := by
  obtain ⟨d,pass,eq⟩ := wrap_pattern (wrap_body (disj a b))
  refine ⟨n,d,pass,eq,?_,?_⟩
  · rw [num,counted h.old,counted h.new]
  · exact h.valid (by obtain ⟨a,u,v,_⟩ := k;cases u <;> cases v <;> rfl) old

end Ecma262.RegExp.Reader.UnicodeRewrite
