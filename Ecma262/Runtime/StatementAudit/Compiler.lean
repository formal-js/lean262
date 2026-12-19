module

public import Ecma262.Runtime.StatementAudit.Grammar
public import Ecma262.Runtime.LoopAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Site where
  tree : Node
  path : List Nat
  tail : Bool

def descend (nt : NT) (tail : Bool) : Bool :=
  match nt with
  | .StatementListItem | .Statement | .IterationStatement | .BreakableStatement => tail
  | _ => false

/-- Remove only grammar chain productions, retaining each child index
and propagating tail position only through the specified alternatives. -/
inductive Focus (c : Config) : NT → Node → List Nat → Bool → Site → Prop where
  | leaf (member : nt ∈ leaves) :
      Focus c nt (.production nt ts ρ xs) path tail ⟨.production nt ts ρ xs,path,tail⟩
  | next (mem : nt ∈ wrappers) (edge : Edge c nt ρ k σ)
      (inner : Focus c k (.production k us σ ys) (0::path) (descend nt tail) s) :
      Focus c nt (.production nt ts ρ [.production k us σ ys]) path tail s

inductive Order (c : Config) : Node → List Nat → Bool → List Site → Prop where
  | first (item : Focus c .StatementListItem x (0::path) tail s) :
      Order c (.production .StatementList ts ρ [x]) path tail [s]
  | more (prior : Order c prev (0::path) tail sites)
      (item : Focus c .StatementListItem x (1::path) (tail && !Tail.containsUsing prev) s) :
      Order c (.production .StatementList ts ρ [prev,x]) path tail (sites ++ [s])

variable {c cfg : Config} {nt : NT} {x : Node} {path : List Nat} {tail : Bool}
    {r : Realm} {opts : Options} {s : Site} {sites : List Site}

theorem focus (chain : Chain c ev nt x) (path : List Nat) (tail : Bool) :
    ∃ s, Focus c nt x path tail s := by
  induction chain generalizing path tail with
  | base m _ => exact ⟨_,.leaf m⟩
  | wrap m e _ ih =>
    obtain ⟨s,p⟩ := ih (0::path) (descend _ tail)
    exact ⟨s,.next m e p⟩

theorem order (items : Items c ev x) (path : List Nat) (tail : Bool) :
    ∃ sites, Order c x path tail sites := by
  induction items generalizing path with
  | first one =>
    obtain ⟨s,p⟩ := focus one (0::path) tail
    exact ⟨_,.first p⟩
  | more prev one ih =>
    obtain ⟨sites,prior⟩ := ih (0::path)
    obtain ⟨s,p⟩ := focus one (1::path) (tail && !Tail.containsUsing _)
    exact ⟨_,.more prior p⟩

theorem compile_wrapper (m : nt ∈ wrappers) (node : Node) (ts : Grammar.Stream) (ρ : Env)
    (r : Realm) (opts : Options) (path : List Nat) (cfg : Config) (tail : Bool) :
    compile r opts (.production nt ts ρ [node]) path cfg tail =
      compile r opts node (0::path) cfg (descend nt tail) := by
  have pieces_eq : pieces r opts nt [node] path cfg tail =
      (compile r opts node (0::path) cfg (descend nt tail)).map (fun p => [p]) := by
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,compile]
    have pos : (Tail.child nt [node] 0 && tail) = descend nt tail := by
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> cases tail <;> rfl
    rw [pos]
    cases eq : Node.fold (compileNode r opts) node (0::path) cfg (descend nt tail)
    · rfl
    · simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces r opts _ [node] path cfg tail
      rw [pieces_eq]
    generalize compile _ _ _ _ _ _ = ans
    cases ans with
    | error => rfl
    | ok p => cases p <;> rfl

theorem Focus.compile_eq (f : Focus c nt x path tail s) (r : Realm) (opts : Options)
    (cfg : Config) :
    compile r opts x path cfg tail = compile r opts s.tree s.path cfg s.tail := by
  induction f with
  | leaf => rfl
  | next m _ _ ih => exact (compile_wrapper m _ _ _ _ _ _ _ _).trans ih

theorem Focus.size_le {c : Config} {x : Node} {s : Site} {path : List Nat} {nt : NT} {tail : Bool}
    (p : Focus c nt x path tail s) : sizeOf s.tree ≤ sizeOf x := by
  induction p <;> simp_all <;> omega

end Ecma262.Runtime.StatementAudit
