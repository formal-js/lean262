module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteSelection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite.Compiles
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- The local compiler is defined in every Unicode record and in either
direction at a genuine occurrence of the subexpression. -/
def Body (node : Node) : Prop :=
  ∀ root path, Position root node path → ∀ annex {m : Mode}, hasEitherUnicodeFlag m = true →
    ∀ (r : Record m) (dir : Direction),
      (node.fold (Compilation.emit root annex) path r dir).isSome = true

def Meaning (nt : NT) (node : Node) : Prop :=
  if active nt then Body node else
    match nt with
    | .Quantifier => (compileQuantifier node).isSome = true
    | .QuantifierPrefix => (compileQuantifierPrefix node).isSome = true
    | _ => True

/-- Retain exact terminal spellings to prove the dot, assertions and
quantifier operators succeed, plus the proofs for recursive children. -/
inductive Children : List Atom → List Node → Prop
| nil : Children [] []
| call {nt args part e cs rest ns} :
    Meaning nt (.production nt part e cs) → Children rest ns →
    Children (.call nt args :: rest) (.production nt part e cs :: ns)
| chars {text ts rest ns} : spelling ts = text → Children rest ns →
    Children (.chars text :: rest) (.terminal ts :: ns)
| word {ws ts rest ns} : Children rest ns → Children (.word ws :: rest) (.terminal ts :: ns)
| char {c ts rest ns} : Children rest ns → Children (.char c :: rest) (.terminal ts :: ns)
| look {b as rest ns} : Children rest ns → Children (.look b as :: rest) ns
| noLT {rest ns} : Children rest ns → Children (.noLT :: rest) ns
| skip {a rest ns} : Children rest ns → Children (.opt a :: rest) ns
| take {a rest ns} : Children (a :: rest) ns → Children (.opt a :: rest) ns
| token {nt args t cs rest ns} : Children rest ns → Children (.token nt args :: rest) (.token nt t cs :: ns)

variable {nt : NT} {r : Rule} {xs : List Node} {ts rest part : Grammar.Stream}
    {e : Env} {c : Config} {body : List Atom}

theorem quantifier (off : active nt = false) (mem : r ∈ productions c nt)
    (cs : Children r.rhs xs) : Meaning nt (.production nt ts e xs) := by
  unfold Meaning
  rw [ite_eq_right (by rw [off];decide)]
  split <;> try trivial
  all_goals first | change r ∈ rulesQuantifier at mem | change r ∈ rulesQuantifierPrefix at mem
  all_goals
    simp only [rulesQuantifier,rulesQuantifierPrefix,List.mem_cons,List.not_mem_nil,or_false] at mem
    repeat' (first | (rcases mem with rfl | mem) | cases mem)
  all_goals
    cases cs <;> repeat' (rename_i more; change Children _ _ at more; cases more)
  all_goals first | rfl | skip
  all_goals
    try simp only [Meaning,active,ite_false,Bool.false_eq_true] at *
    first
    | (simp only [compileQuantifier,Node.children,List.head?_cons,Option.bind_eq_bind,Option.bind_some]
       apply Ecma262.RegExp.Reader.UnicodeRewrite.Domain.good_bind;assumption;intro;rfl)
    | simp_all [compileQuantifierPrefix,Node.children,Node.text,Node.span]

private theorem literal {k : Env} (p : CodePoint) :
    Body (.production .Atom (input [p]) k [rawNode p baseEnv]) := by
  intro root path pos a m uni rec' dir
  change (characterMatcher (d := dir) rec' p.val).isSome = true
  have size : p.val < (if m == .bmp then 65536 else 1114112) := by
    cases m <;> first | contradiction | exact p.isLt
  rw [characterMatcher,dite_eq_left size];rfl


theorem index {node root : Node} {path : List Nat} (p : Position root node path) :
    (countLeftCapturingParensBefore root path).isSome = true := by
  simpa only [List.append_nil] using p [] rfl

private theorem child {node sub root : Node} {path : List Nat} {i : Nat} {annex : Bool}
    {m : Mode} {r : Record m} {dir : Direction} (p : Position root node path)
    (u : hasEitherUnicodeFlag m = true)
    (on : Body sub) (atIndex : node.children[i]? = some sub) :
    (sub.fold (Compilation.emit root annex) (path ++ [i]) r dir).isSome = true :=
  on _ _ (p.child atIndex) _ u _ _

theorem active_node (act : active nt = true) (mem : r ∈ productions {} nt)
    (ok : r.rhs.all regular = true) (cs : Children r.rhs xs) :
    Body (.production nt ts e xs) := by
  unfold active at act
  split at act <;> try contradiction
  all_goals
    first
    | change r ∈ rulesPattern at mem
    | change r ∈ rulesDisjunction at mem
    | change r ∈ rulesAlternative at mem
    | change r ∈ rulesTerm at mem
    | change r ∈ rulesAssertion at mem
    | change r ∈ rulesAtom at mem
  all_goals
    simp only [rulesPattern,rulesDisjunction,rulesAlternative,rulesTerm,rulesAssertion,rulesAtom,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    repeat' (first | (rcases mem with rfl | mem) | cases mem)
  all_goals try contradiction
  all_goals
    cases cs <;> repeat' (rename_i more; change Children _ _ at more; cases more)
  all_goals
    clear act ok
    try simp only [Meaning,active,ite_true,ite_false,Bool.false_eq_true] at *
    intro root path pos a m uni rec' dir
    rw [folded]
    simp only [Node.children,List.map_cons,List.map_nil]
    dsimp only [Compilation.emit,Compilation.step,Node.symbol,Node.children,compileAssertion,
      Compilation.atomWith,Option.bind_eq_bind]
  all_goals
    repeat' first | rfl | assumption | exact index pos | (apply child pos uni;assumption;rfl) | apply Ecma262.RegExp.Reader.UnicodeRewrite.Domain.good_bind | intro
  all_goals simp_all only [Node.text,Node.span,Option.pure_def,Option.isSome_some]


private theorem call (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt)
    (d : Chart.D c e r.rhs (part ++ ts) ts)
    (free : Free (part ++ ts)) (children : Children r.rhs d.forest) :
    Meaning nt (.production nt part e d.forest) := by
  by_cases act : active nt = true
  · have rule := main_rule main act mem
    unfold Meaning; rw [ite_eq_left act]
    rcases inspect act rule d free with ⟨rfl,eq⟩|⟨ok,_⟩
    · generalize r.rhs = rhs at d eq
      subst rhs
      obtain ⟨p,rfl,h,_⟩ := original d
      rw [h]
      exact literal p
    exact active_node act rule ok children
  exact quantifier (Bool.eq_false_iff.mpr act) mem children

private theorem drop_one {t : Token} (h : Free (t :: ts)) : Free ts :=
  Free.tail (ts := [t]) h

theorem forest (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c e body ts rest) (free : Free ts) : Children body d.forest := by
  induction d with
  | done => exact .nil
  | chars h _ ih => exact .chars ((AnnexAudit.Priority.spelled _).trans h) (ih free.tail)
  | char _ _ ih => exact .char (ih (drop_one free))
  | word _ _ ih => exact .word (ih (drop_one free))
  | noLT _ _ ih => exact .noLT (ih free)
  | look _ _ ih => exact .look (ih free)
  | skip _ ih => exact .skip (ih free)
  | take _ ih => exact .take (ih free)
  | token _ _ _ ih => exact .token (ih (drop_one free))
  | call mem _ sub _ _ ih next => exact .call (call main mem sub free (ih free)) (next free.tail)

/-- A successful parse in the specified source domain compiles, even
before enforcing the early errors or imposing any bound on output size. -/
theorem parse {args} {m : Mode} (u : hasEitherUnicodeFlag m = true)
    (main : (c.annexB && !c.unicodePattern) = false)
    (d : Parse c .Pattern args ts) (free : Free ts) (r : Record m) :
    (compile (root d) c.annexB r).isSome = true := by
  have cs := forest main d free
  rw [Reader.root_forest] at cs
  have full {node} (h : Children [.call .Pattern args] [node]) : Body node := by
    cases h with | call h _ => exact h
  unfold compile
  apply Ecma262.RegExp.Reader.UnicodeRewrite.Domain.good_bind
  · exact full cs _ _ (.here _) _ u _ _
  · intro;rfl

theorem compiled {slots : Slots} (u : Unicode slots.flags) (h : Direct slots.source)
    (yes : Escape.parses slots slots.source slots.pattern) : (Executable.compiled slots).isSome = true := by
  have domain := congrArg Option.isSome (Executable.compiled_eq slots)
  rw [Option.isSome_map] at domain
  rw [domain]
  obtain ⟨n,d,_,eq,_⟩ := (accepted_iff u yes _ _).mp yes
  have mode : hasEitherUnicodeFlag (modeOf slots.flags) = true := by
    unfold Unicode at u
    unfold modeOf
    split <;> first | rfl | (split <;> first | rfl | simp_all)
  rw [← eq]
  exact parse mode (by simp [config]) d h.input_free slots.record

end Ecma262.RegExp.Reader.NestedRewrite.Compiles
