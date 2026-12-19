module

public import Ecma262.RegExp.Reader.Escape.LeafEscape

@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

def Meaning (nt : NT) (node : Node) : Prop :=
  if active nt then Body node else Compiles.Meaning nt node

/-- Only the child shapes consumed by the outer matcher compiler. -/
inductive Row : List Atom → List Node → Prop
| nil : Row [] []
| call {nt args part e cs rest ns} :
    Meaning nt (.production nt part e cs) → Row rest ns →
    Row (.call nt args :: rest) (.production nt part e cs :: ns)
| chars {text ts rest ns} : spelling ts = text → Row rest ns →
    Row (.chars text :: rest) (.terminal ts :: ns)
| word {ws ts rest ns} : Row rest ns → Row (.word ws :: rest) (.terminal ts :: ns)
| char {c ts rest ns} : Row rest ns → Row (.char c :: rest) (.terminal ts :: ns)
| look {b as rest ns} : Row rest ns → Row (.look b as :: rest) ns
| noLT {rest ns} : Row rest ns → Row (.noLT :: rest) ns
| skip {a rest ns} : Row rest ns → Row (.opt a :: rest) ns
| take {a rest ns} : Row (a :: rest) ns → Row (.opt a :: rest) ns
| token {nt args t cs rest ns} : Row rest ns → Row (.token nt args :: rest) (.token nt t cs :: ns)

def passive : Atom → Bool
  | .call nt _ => !active nt
  | .opt atom => passive atom
  | _ => true

variable {nt : NT} {r : Rule} {xs : List Node} {ts rest part : Grammar.Stream}
    {e : Env} {c : Config} {body : List Atom}

/-- Quantifier subderivations are independent of the enclosing capture
context, so their original totality proof applies unchanged. -/
theorem Row.passive (cs : Row body xs) (ok : body.all Leaf.passive = true) :
    Compiles.Children body xs := by
  induction cs with
  | nil => exact .nil
  | chars h _ ih => exact .chars h (ih (Bool.and_eq_true_iff.mp ok).2)
  | char _ ih => exact .char (ih (Bool.and_eq_true_iff.mp ok).2)
  | word _ ih => exact .word (ih (Bool.and_eq_true_iff.mp ok).2)
  | token _ ih => exact .token (ih (Bool.and_eq_true_iff.mp ok).2)
  | noLT _ ih => exact .noLT (ih (Bool.and_eq_true_iff.mp ok).2)
  | look _ ih => exact .look (ih (Bool.and_eq_true_iff.mp ok).2)
  | skip _ ih => exact .skip (ih (Bool.and_eq_true_iff.mp ok).2)
  | take _ ih => exact .take (ih ok)
  | call h _ ih =>
    obtain ⟨off,tail⟩ := Bool.and_eq_true_iff.mp ok
    simp [Leaf.passive] at off
    simp only [Meaning,off,Bool.false_eq_true,ite_false] at h
    exact .call h (ih tail)

theorem inactive (off : active nt = false) (mem : r ∈ productions c nt)
    (cs : Row r.rhs xs) : Meaning nt (.production nt ts e xs) := by
  rw [Meaning,ite_eq_right (by simp [off])]
  by_cases quant : nt = .Quantifier ∨ nt = .QuantifierPrefix
  · apply Compiles.quantifier off mem
    apply cs.passive
    have table : (productions c nt).all (fun rule => rule.rhs.all passive) = true := by
      rcases quant with rfl|rfl <;> rfl
    exact List.all_eq_true.mp table r mem
  rw [Compiles.Meaning,ite_eq_right (by simp [off])]
  · trivial
  · exact fun h => quant (.inl h)
  · exact fun h => quant (.inr h)

theorem layer (act : active nt = true) (mem : r ∈ productions {} nt)
    (ok : r.rhs.all regular = true) (cs : Row r.rhs xs) :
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
  all_goals cases cs <;> repeat' (rename_i more; change Row _ _ at more; cases more)
  all_goals
    clear act ok
    try simp only [Meaning,Compiles.Meaning,active,ite_true,ite_false,Bool.false_eq_true] at *
    intro k m root path pos site rec' count dir
    rw [folded]
    simp only [Node.children,List.map_cons,List.map_nil]
    dsimp only [Compilation.emit,Compilation.step,Node.symbol,Node.children,compileAssertion,
      Compilation.atomWith,Option.bind_eq_bind]
  all_goals
    repeat' first | rfl | assumption | exact index pos |
      (apply child pos site; exact count; assumption; rfl) | apply Leaf.bind | intro
  all_goals simp_all only [Node.text,Node.span,Option.pure_def,Option.isSome_some]

end Ecma262.RegExp.Reader.Leaf
