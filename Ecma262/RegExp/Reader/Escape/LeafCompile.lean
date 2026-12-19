module

public import Ecma262.RegExp.Reader.Escape.LeafRows

@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite NestedRewrite EscapedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {nt : NT} {r : Rule} {ts rest part : Grammar.Stream} {e : Env}
    {c : Config} {body : List Atom} {k : Context} {m : Mode} {tree : Node}

theorem production (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (d : Chart.D c e r.rhs (part ++ ts) ts)
    (cs : Leaf.Row r.rhs d.forest) : Meaning nt (.production nt part e d.forest) := by
  by_cases act : active nt = true
  · rw [Meaning,ite_eq_left act]
    have rule := main_rule main act mem
    rcases unfoldRule act rule with ⟨rfl,rawEq⟩|⟨rfl,other⟩|⟨ok,_⟩
    · generalize r.rhs = rhs at d rawEq
      subst rhs
      exact raw d
    · generalize r.rhs = rhs at d other
      rcases other with rfl|rfl
      · exact escape main d
      exact bracket d
    exact layer act rule ok cs
  exact inactive (Bool.eq_false_iff.mpr act) mem cs

theorem forest (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c e body ts rest) : Leaf.Row body d.forest := by
  induction d with
  | done => exact .nil
  | chars h _ ih => exact .chars ((AnnexAudit.Priority.spelled _).trans h) ih
  | char _ _ ih => exact .char ih
  | word _ _ ih => exact .word ih
  | noLT _ _ ih => exact .noLT ih
  | look _ _ ih => exact .look ih
  | skip _ ih => exact .skip ih
  | take _ ih => exact .take ih
  | token _ _ _ ih => exact .token ih
  | call mem _ sub _ _ ih next => exact .call (production main mem sub ih) next

theorem checked {xs : List Node} (set : e .UnicodeSetsMode = k.sets)
    (valid : validPattern k.annex (.production .Pattern ts e xs) = true) :
    let root := Node.production .Pattern ts e xs
    checks k root (countLeftCapturingParensWithin root) root = true := by
  let n := Node.production .Pattern ts e xs
  change (if decide (countLeftCapturingParensWithin n < 2^32 - 1) && validGroupNames n then
      n.fold (fun node below => validPatternNode k.annex (e .UnicodeSetsMode) n
        (countLeftCapturingParensWithin n) node && below.all id) else false) = true at valid
  rw [set] at valid
  split at valid <;> first | exact valid | contradiction

theorem parse {args : List Argument} (main : (c.annexB && !c.unicodePattern) = false)
    (d : Parse c .Pattern args ts) (u : hasEitherUnicodeFlag m = true)
    (set : bindArgs c (fun _ => false) args .UnicodeSetsMode = k.sets)
    (valid : validPattern k.annex (root d) = true)
    (sets : Available k.annex m (root d)) (r : Record m)
    (count : r.capturingGroupsCount = countLeftCapturingParensWithin (root d)) :
    (compile (root d) k.annex r).isSome = true := by
  have cs := forest main d
  rw [Reader.root_forest] at cs
  have atRoot {n} (row : Leaf.Row [.call .Pattern args] [n]) : Leaf.Body n := by
    cases row with | call h _ => exact h
  have head := atRoot cs
  have checks : UnicodeRewrite.checks k (root d) (countLeftCapturingParensWithin (root d)) (root d) = true := by
    cases d with
    | call _ _ _ _ next => cases next;exact checked set valid
  unfold compile
  exact Leaf.bind (head k _ _ (.here _) ⟨u,checks,sets⟩ r count .forward) (fun _ => rfl)



/-- The only unproved obligations remaining in this reduction are the
standalone class and Unicode-property compilers. This does not assume
a result for any enclosing Atom, Assertion, Term or Pattern. -/
theorem compile_sets {slots : Slots} (u : Unicode slots.flags)
    (yes : Escape.parses slots slots.source slots.pattern)
    (sets : Available slots.annexB (modeOf slots.flags) slots.pattern) :
    (Executable.compiled slots).isSome = true := by
  let k := context slots.annexB slots.flags
  have domain := congrArg Option.isSome (Executable.compiled_eq slots)
  rw [Option.isSome_map] at domain
  rw [domain]
  have proof : accepted k.annex k.unicode k.sets true (UTF16.stringToCodePoints slots.source)
      slots.pattern := (accepted_iff u yes _ _).mp yes
  obtain ⟨n,d,_,eq,_,valid⟩ := proof
  have mode : hasEitherUnicodeFlag (modeOf slots.flags) = true := by
    unfold Unicode at u
    unfold modeOf
    split <;> first | rfl | (split <;> first | rfl | simp_all)
  have set : bindArgs (cfgN k n) (fun _ => false) k.flags .UnicodeSetsMode = k.sets := by
    cases k with | mk _ y z _ => cases y <;> cases z <;> rfl
  rw [← eq] at sets valid ⊢
  exact parse (k := k) (c := cfgN k n) k.main d mode set valid sets slots.record
    (by rw [eq];rfl)

theorem compiled {slots : Slots} (u : Unicode slots.flags)
    (yes : Escape.parses slots slots.source slots.pattern)
    (clean : intrinsic slots.pattern = true) : (Executable.compiled slots).isSome = true :=
  compile_sets u yes (supply clean)

end Ecma262.RegExp.Reader.Leaf
