module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteTail

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite

/-- A rewriting may insert arbitrary descendants under a literal atom.
All capture-relevant observations at corresponding paths must agree,
including the arities used in MightBothParticipate. -/
structure Family (x y : Node) : Prop where
  count : countLeftCapturingParensWithin x = countLeftCapturingParensWithin y
  groups : ∀ pre, locs .GroupSpecifier x pre = locs .GroupSpecifier y pre
  splits : ∀ pre (test : List Nat → Nat → Bool),
    (locs .Disjunction x pre).any (fun p => test p.path p.node.children.length) =
      (locs .Disjunction y pre).any (fun p => test p.path p.node.children.length)
  before : ∀ path a b, countLeftCapturingParensBefore x path = some a →
    countLeftCapturingParensBefore y path = some b → a = b

inductive Pairs (P : Node → Node → Prop) : List Node → List Node → Prop
| nil : Pairs P [] []
| cons {x y xs ys} : P x y → Pairs P xs ys → Pairs P (x :: xs) (y :: ys)

variable {x y : Node} {xs ys : List Node} {nt : NT} {ts us : Grammar.Stream} {e : Env}

theorem Pairs.map {P Q : Node → Node → Prop} (f : ∀ {x y}, P x y → Q x y)
    (ps : Pairs P xs ys) : Pairs Q xs ys := by
  induction ps with
  | nil => exact .nil
  | cons h _ ih => exact .cons (f h) ih

theorem Pairs.length {P : Node → Node → Prop} (ps : Pairs P xs ys) : xs.length = ys.length := by
  induction ps <;> simp_all only [List.length_cons]

theorem Pairs.get {P : Node → Node → Prop} (ps : Pairs P xs ys) (i : Nat)
    (a : xs[i]? = some x) (b : ys[i]? = some y) : P x y := by
  induction ps generalizing i with
  | nil => simp at a
  | cons h _ ih =>
    cases i with
    | zero => cases a;cases b;exact h
    | succ i => exact ih i a b

theorem Pairs.counts (ps : Pairs Family xs ys) :
    xs.map countLeftCapturingParensWithin = ys.map countLeftCapturingParensWithin := by
  induction ps with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,h.count,ih]

def childrenAt (nt : NT) (ns : List Node) (pre : List Nat) (i : Nat) :=
  ((ns.map (Node.fold (visit nt))).zipIdx i).flatMap fun (child,j) => child (pre ++ [j])

theorem locationsAt (nt : NT) (x : Node) (pre : List Nat) :
    locs nt x pre = (if x.symbol == some nt then [LocatedNode.mk x pre] else []) ++
      childrenAt nt x.children pre 0 := by rw [locs,folded];rfl

theorem Pairs.groups (ps : Pairs Family xs ys) (pre : List Nat) (i : Nat) :
    childrenAt .GroupSpecifier xs pre i = childrenAt .GroupSpecifier ys pre i := by
  unfold childrenAt
  induction ps generalizing i with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons,List.zipIdx_cons,List.flatMap_cons,ih]
    exact congrArg (· ++ _) (h.groups _)

theorem Pairs.splits (ps : Pairs Family xs ys) (pre : List Nat) (i : Nat)
    (test : List Nat → Nat → Bool) :
    (childrenAt .Disjunction xs pre i).any (fun p => test p.path p.node.children.length) =
      (childrenAt .Disjunction ys pre i).any (fun p => test p.path p.node.children.length) := by
  unfold childrenAt
  induction ps generalizing i with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons,List.zipIdx_cons,List.flatMap_cons,List.any_append,ih]
    exact congrArg (· || _) (h.splits _ test)


theorem Family.refl (x : Node) : Family x x :=
  ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ a b => Option.some.inj (a.symm.trans b)⟩

private theorem zero_sum (i : Nat) (h : (xs.map countLeftCapturingParensWithin).sum = 0) :
    ((xs.take i).map countLeftCapturingParensWithin).sum = 0 ∧
    ∀ x, xs[i]? = some x → countLeftCapturingParensWithin x = 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at h
    cases i with
    | zero => exact ⟨rfl,fun y e => by cases e; exact h.1⟩
    | succ i =>
      obtain ⟨a,b⟩ := ih i h.2
      exact ⟨by rw [List.take_succ_cons,List.map_cons,List.sum_cons,h.1,a],b⟩

private theorem zero_before {path : List Nat} {n : Nat}
    (count : countLeftCapturingParensWithin x = 0)
    (known : countLeftCapturingParensBefore x path = some n) : n = 0 := by
  induction path generalizing x n with
  | nil => cases known;rfl
  | cons i path ih =>
    rw [Ecma262.RegExp.Reader.Leading.Inverse.belowCount,Nat.add_eq_zero_iff] at count
    obtain ⟨a,b⟩ := zero_sum i count.2
    simp only [countLeftCapturingParensBefore,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at known
    obtain ⟨child,get,m,next,rfl⟩ := known
    rw [a,count.1,ih (b _ get) next]

theorem Family.literal (cx : countLeftCapturingParensWithin x = 0)
    (cy : countLeftCapturingParensWithin y = 0)
    (gx : ∀ pre, locs .GroupSpecifier x pre = []) (gy : ∀ pre, locs .GroupSpecifier y pre = [])
    (sx : ∀ pre, locs .Disjunction x pre = []) (sy : ∀ pre, locs .Disjunction y pre = []) :
    Family x y := by
  refine ⟨cx.trans cy.symm,fun p => (gx p).trans (gy p).symm,?_,?_⟩
  · intro p test;rw [sx,sy]
  · intro path a b i j;exact (zero_before cx i).trans (zero_before cy j).symm

theorem Family.node (ng : nt ≠ .GroupSpecifier) (ps : Pairs Family xs ys)
    (cap : isCapturingGroup (.production nt ts e xs) = isCapturingGroup (.production nt us e ys)) :
    Family (.production nt ts e xs) (.production nt us e ys) := by
  constructor
  · rw [Ecma262.RegExp.Reader.Leading.Inverse.belowCount,Ecma262.RegExp.Reader.Leading.Inverse.belowCount,cap];simp only [Node.children,ps.counts]
  · intro p
    rw [locationsAt,locationsAt]
    simp only [Node.symbol,beq_iff_eq,Option.some.injEq,ng,ite_false,Node.children,ps.groups]
  · intro p test
    rw [locationsAt,locationsAt]
    rw [List.any_append,List.any_append]
    congr 1
    case e_y => exact ps.splits p 0 test
    by_cases a : nt = .Disjunction
    · simp [a,Node.symbol,Node.children,ps.length]
    simp [Node.symbol,a]
  · intro path a b i j
    cases path with
    | nil => cases i;cases j;rfl
    | cons k path =>
      simp only [countLeftCapturingParensBefore,Node.children,Option.bind_eq_bind,
        Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at i j
      obtain ⟨child,read,m,next,rfl⟩ := i
      obtain ⟨other,got,n,more,rfl⟩ := j
      rw [cap,List.map_take,List.map_take,ps.counts,(ps.get k read got).before path _ _ next more]


theorem Family.named (h : Family x y) : namedGroups x = namedGroups y := by
  unfold namedGroups
  rw [show locatedNodes .GroupSpecifier x = locatedNodes .GroupSpecifier y from h.groups []]

theorem Family.validGroups (h : Family x y) : validGroupNames x = validGroupNames y := by
  have both (u v : List Nat) : mightBothParticipate x u v = mightBothParticipate y u v :=
    by
      have align := h.splits [] (fun (p : List Nat) len =>
        len == 3 && (((p ++ [0]).isPrefixOf u && (p ++ [2]).isPrefixOf v) ||
        ((p ++ [0]).isPrefixOf v && (p ++ [2]).isPrefixOf u)))
      exact congrArg Bool.not align
  unfold validGroupNames
  rw [h.named];simp only [both]

theorem Family.atName {gs : List (LocatedNode × JSString)} (h : Family x y)
    (eq : namedGroups x = some gs) (g : LocatedNode × JSString) (m : g ∈ gs) :
    countLeftCapturingParensBefore x g.1.path = countLeftCapturingParensBefore y g.1.path := by
  obtain ⟨i,hi⟩ := UnicodeDisplay.numbered (decoded eq g m)
  obtain ⟨j,hj⟩ := UnicodeDisplay.numbered (decoded (h.named.symm.trans eq) g m)
  rw [hi,hj,h.before _ _ _ hi hj]

theorem Family.names (h : Family x y) : captureNames x = captureNames y := by
  unfold captureNames
  rw [← h.named]
  cases eq : namedGroups x with
  | none => rfl
  | some gs =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    apply map_eq
    intro pair m
    rw [h.atName eq pair m]

theorem Family.indices (h : Family x y) (name : Node) : namedIndices x name = namedIndices y name := by
  unfold namedIndices groupSpecifiersThatMatch
  rw [← h.named]
  cases eq : namedGroups x with
  | none => cases capturingGroupName name <;> rfl
  | some gs =>
    cases capturingGroupName name with
    | none => rfl
    | some s =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      apply map_eq
      intro loc m
      obtain ⟨⟨node,n⟩,mem,found⟩ := List.mem_filterMap.mp m
      dsimp only at found
      split at found
      · cases found
        have same := h.atName eq _ mem
        dsimp only at same
        rw [same]
      contradiction
end Ecma262.RegExp.Reader.NestedRewrite
