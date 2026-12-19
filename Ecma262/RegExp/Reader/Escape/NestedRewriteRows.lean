module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteEdit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def active : NT → Bool
  | .Pattern | .Disjunction | .Alternative | .Term | .Atom | .Assertion => true
  | _ => false

inductive Row : List Atom → List Node → List Node → Prop
| nil : Row [] [] []
| call {nt args s t e cs ds rest ns ms} :
    (if active nt then Edit (.production nt s e cs) (.production nt t e ds)
     else s = t ∧ cs = ds) →
    Row rest ns ms → Row (.call nt args :: rest)
      (.production nt s e cs :: ns) (.production nt t e ds :: ms)
| chars {text ts rest ns ms} :
    Row rest ns ms → Row (.chars text :: rest) (.terminal ts :: ns) (.terminal ts :: ms)
| skip {a rest ns ms} : Row rest ns ms → Row (.opt a :: rest) ns ms
| take {a rest ns ms} : Row (a :: rest) ns ms → Row (.opt a :: rest) ns ms

variable {nt : NT} {r : Rule} {xs ys : List Node} {ts us : Grammar.Stream} {e : Env}
    {root other : Node} {path : List Nat} {x y : Node}

theorem Edit.below (h : Edit x y) (a : Bool) (fam : Family root other)
    {n m : Node} (p : Position root n path) (q : Position other m path) (i : Nat)
    (l : n.children[i]? = some x) (r : m.children[i]? = some y) :
    (describe root a x (path ++ [i])).map Subtype.val =
      (describe other a y (path ++ [i])).map Subtype.val :=
  h.shape _ _ _ _ fam (p.child l) (q.child r)

theorem Row.safe {body} (row : Row body xs ys) : Pairs Safe xs ys := by
  induction row with
  | nil => exact .nil
  | chars _ ih => exact .cons (.fixed _) ih
  | take _ ih | skip _ ih => exact ih
  | call h _ ih =>
    split at h
    · exact .cons h.toSafe ih
    rcases h with ⟨rfl,rfl⟩
    exact .cons (.fixed _) ih


def metadata : NT → Bool
  | .Quantifier | .RegularExpressionModifiers | .GroupSpecifier => true
  | _ => false

def regular : Atom → Bool
  | .call n _ => active n || metadata n
  | .chars _ => true
  | .opt (.call .GroupSpecifier _) => true
  | _ => false

/-- Each recursive Pattern production acts by congruence on matcher
descriptions. Literal atoms are handled separately, including changes
to their production and arity. -/
theorem Row.edit (act : active nt = true) (mem : r ∈ productions {} nt)
    (ok : r.rhs.all regular = true) (cs : Row r.rhs xs ys) :
    Edit (.production nt ts e xs) (.production nt us e ys) := by
  have pairs := cs.safe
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
    cases cs <;> repeat' (rename_i more; change Row _ _ _ at more; cases more)
  all_goals
    clear ok act
    try simp only [active,ite_true,Bool.false_eq_true,ite_false] at *
    try (obtain ⟨rfl,rfl⟩ := ‹_ = _ ∧ _ = _›; simp_all only [eq_self,and_self])
    try (obtain ⟨rfl,rfl⟩ := ‹_ = _ ∧ _ = _›; simp_all only [eq_self,and_self])
    refine ⟨Safe.node (by decide) pairs rfl (by intros;rfl),?_⟩
    intro old new a path fam p q
    conv => lhs; rw [describe]
    conv => rhs; rw [describe]
  all_goals first | rfl | skip
  all_goals try simp only [number fam p q]
  all_goals
    first
    | (rename_i h j
       have hs := h.below a fam p q 0 rfl rfl
       first | have js := j.below a fam p q 1 rfl rfl | have js := j.below a fam p q 2 rfl rfl
       rcases Ecma262.RegExp.Reader.UnicodeRewrite.parallel hs with ⟨l,r⟩|⟨_,_,_,l,r⟩ <;>
         rcases Ecma262.RegExp.Reader.UnicodeRewrite.parallel js with ⟨b,c⟩|⟨_,_,_,b,c⟩ <;>
         rw [l,r,b,c] <;> rfl)
    | (rename_i h
       first
       | have hs := h.below a fam p q 0 rfl rfl
       | have hs := h.below a fam p q 1 rfl rfl
       | have hs := h.below a fam p q 2 rfl rfl
       | have hs := h.below a fam p q 3 rfl rfl
       | have hs := h.below a fam p q 5 rfl rfl
       try simp only [h.count]
       rcases Ecma262.RegExp.Reader.UnicodeRewrite.parallel hs with ⟨l,r⟩|⟨_,_,_,l,r⟩ <;> rw [l,r] <;> rfl)


end Ecma262.RegExp.Reader.NestedRewrite
