module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteGrammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed Respell.Mixed.Context
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Context} {n : Nat} {x y z : Node} {ts rest : Grammar.Stream}
    {body : List Atom} {ns : List Node} {xs ys : Source} {nt : NT}

private theorem body_at {r : Rule} {ρ e : Env} {args : List Argument}
    {cs : List Node} {span : Grammar.Stream}
    (a : DerivesAt k n ρ [.call nt args] ts [] [.production nt span e cs])
    (only : productions (cfgN k n) nt = [r]) :
    ts = span ∧ e = bindArgs (cfgN k n) ρ args ∧ DerivesAt k n e r.rhs ts [] cs := by
  obtain ⟨d,o,f⟩ := a
  cases d with
  | call mem _ sub _ next =>
    cases next
    rw [only] at mem
    cases List.mem_singleton.mp mem
    simp only [Derivation.forest,List.cons.injEq,Node.production.injEq] at f
    obtain ⟨⟨_,rfl,rfl,rfl⟩,_⟩ := f
    exact ⟨List.append_nil _,rfl,sub,o.2.1,rfl⟩

private theorem disjunction {e : Env} {cs : List Node} {span : Grammar.Stream}
    (a : DerivesAt k n k.env [.call .Disjunction pass] ts [] [.production .Disjunction span e cs])
    (split : cs = [x,z,y]) : ts = span ∧ e = k.env ∧ DerivesAt k n k.env row ts [] cs := by
  obtain ⟨d,o,f⟩ := a
  cases d with
  | call mem _ sub _ next =>
    cases next
    simp only [Derivation.forest,List.cons.injEq,Node.production.injEq] at f
    obtain ⟨⟨_,rfl,rfl,rfl⟩,_⟩ := f
    change _ ∈ rulesDisjunction at mem
    rcases List.mem_cons.mp mem with rfl|last
    · obtain ⟨_,_,_,eq⟩ := Inverse.one sub
      rw [eq] at split
      simp at split
    cases List.mem_singleton.mp last
    refine ⟨List.append_nil _,k.same,?_⟩
    have h : DerivesAt k n (bindArgs (cfgN k n) k.env pass) row _ [] sub.forest :=
      ⟨sub,o.2.1,rfl⟩
    exact Eq.mp (congrArg (fun ρ => DerivesAt k n ρ row _ [] sub.forest)
      (show bindArgs (cfgN k n) k.env pass = k.env from k.same)) h

private theorem row_parts (h : DerivesAt k n k.env row ts [] [x,z,y]) :
    z = .terminal (input [124]) ∧
    DerivesAt k n k.env [.call .Alternative pass] ts (input [124] ++ y.span) [x] ∧
    DerivesAt k n k.env [.call .Disjunction pass] y.span [] [y] := by
  obtain ⟨d,o,f⟩ := h
  cases d with
  | call mem on sub guard next =>
    cases next with
    | @chars _ _ _ suffix _ ps eq right =>
      have eq' : ps = [124] := by
        rcases ps with _|⟨p,_|⟨q,r⟩⟩ <;> simp at eq
        exact congrArg (fun p => [p]) (Fin.ext eq)
      subst ps
      simp only [Derivation.forest,List.cons.injEq] at f
      obtain ⟨rfl,rfl,eq⟩ := f
      have split := right.forest_span
      rw [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_nil] at split
      subst suffix
      have order : recursivelyOrdered right := o.2.2
      exact ⟨rfl,⟨.call mem on sub guard .done,⟨o.1,o.2.1,trivial⟩,rfl⟩,right,order,eq⟩

def Fork (tree : Node) (xs ys : Source) :=
  ∃ ts us e f x z y, tree = .production .Pattern ts e [.production .Disjunction us f [x,z,y]] ∧
    x.span = input xs ∧ y.span = input ys

theorem invert {tree : Node} {source : Source}
    (ok : accepted k.annex k.unicode k.sets true source tree)
    (fork : Fork tree xs ys) (simple : ∀ p ∈ xs, Simple p.val) :
    ∃ n x y, tree = branch (input source) k.env x y ∧
      source = xs ++ 124 :: ys ∧ Represents k x (Mixed.sequence xs) ∧
      DerivesAt k n k.env [.call .Disjunction pass] (input ys) [] [y] ∧
      n = countLeftCapturingParensWithin tree ∧ validPattern k.annex tree := by
  obtain ⟨n,d,o,rfl,num,valid⟩ := ok
  obtain ⟨ts,us,e,f,x,z,y,eq,xs',ys'⟩ := fork
  have deriv : DerivesAt k n (fun _ => false) [.call .Pattern k.flags] (input source) []
      [.production .Pattern ts e [.production .Disjunction us f [x,z,y]]] :=
    ⟨d,o,(root_forest d).trans (by rw [eq])⟩
  obtain ⟨rfl,rfl,body⟩ := body_at (r := ⟨[],[.call .Disjunction pass],.always⟩) deriv rfl
  obtain ⟨rfl,env,parts⟩ := disjunction body rfl
  obtain ⟨rfl,first,right⟩ := row_parts parts
  rw [ys'] at first right
  obtain ⟨left,_,forest⟩ := first
  have split := left.forest_span
  have safe : Inverse.Safe (left.forest.flatMap Node.span) := by
    simp only [forest,List.flatMap_cons,List.flatMap_nil,List.append_nil,xs']
    rw [Inverse.Safe,Inverse.spelling_pts,Inverse.pts_input]
    simpa using simple
  have raw := Inverse.every_child k (c := cfgN k n) k.main left safe
  have rep : Represents k x (Mixed.sequence xs) := by
    obtain ⟨a,b,c,form⟩ := Inverse.one left
    cases (List.singleton_inj.mp (forest.symm.trans form))
    change a = input xs at xs'
    have cert : Represents k (.production .Alternative a b c) (Mixed.sequence (Inverse.pts a)) :=
      raw (.production .Alternative a b c) (by rw [form];exact .head _)
    rw [xs',Inverse.pts_input] at cert
    subst a;exact cert
  rw [forest,List.flatMap_cons,List.flatMap_nil,List.append_nil,xs'] at split
  have src : input source = input (xs ++ 124 :: ys) := by
    rw [← split,show input (xs ++ 124 :: ys) = input xs ++ input (124 :: ys) from List.map_append]
    rfl
  rw [env] at eq
  exact ⟨n,x,y,eq,by simpa only [Inverse.pts_input] using congrArg Inverse.pts src,rep,right,num,valid⟩

end Ecma262.RegExp.Reader.UnicodeRewrite
