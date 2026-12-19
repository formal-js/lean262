module

public import Ecma262.Runtime.SimpleAudit.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SimpleAudit
open Grammar ASI

variable {cfg : Config} {args : List Argument} {ts rest : Grammar.Stream} {ρ : Env}
    {before src : Grammar.Stream} {marks : List Bool} {kw t : Token}
    {role : SemicolonRole} {kind : Option NT}

theorem empty_is_written (d : Parse cfg .EmptyStatement args ts)
    (steps : Steps cfg .EmptyStatement args [] src ts marks (roles .other d)) :
    marks = [false] ∧ src = ts := by
  have shape : roles .other d = [.emptyStatement] := by
    clear steps
    cases d with
    | call rule _ sub _ next =>
      cases next
      change _ ∈ rulesEmptyStatement at rule
      simp only [rulesEmptyStatement,List.mem_singleton] at rule
      cases rule
      change roles .emptyStatement sub ++ [] = _
      generalize _ ++ [] = stream at sub
      cases sub; rename_i last; cases last
      rfl
  have len : marks.length = 1 := steps.count.1.trans (steps.count.2.symm.trans (by rw [shape];rfl))
  have no : marks[0]? ≠ some true := fun hit => (steps.protected hit).1 (by rw [shape];rfl)
  have written : marks = [false] := by
    cases marks with
    | nil => contradiction
    | cons a rest => cases a <;> simp_all
  exact ⟨written,by rw [← steps.restore,written]; cases ts <;> rfl⟩

theorem short_exit (x : Exit) (word : kw.text.map Fin.val = x.word) :
    Nonempty (Parse cfg x.goal args [kw,semi]) := by
  refine ⟨Derivation.call (part := [kw,semi]) (ts := []) (r := ⟨[],[.word x.word,.word [59]],.always⟩)
    ?_ (by simp) (.word word (.word rfl .done)) rfl .done⟩
  rw [exit_rules]
  exact .head _

private theorem exit_role (x : Exit) : childRole .other x.goal = .other := by cases x <;> rfl

/-- The same role is available for the short alternative of all
three restricted statements. The longer alternative is supplied by a
real Reaches proof for the next token with these exact parameters. -/
theorem mandatory_exit (x : Exit) (word : kw.text.map Fin.val = x.word)
    (line : t.lineBefore = true)
    (first : Reaches cfg t rest (bindArgs cfg (fun _ => false) args) .other
      [.call x.child x.params] [] role false kind) :
    mandatory cfg x.goal args [kw] t rest := by
  refine ⟨line,⟨role,kind,?_⟩,.other,?_,rfl⟩
  · refine Reaches.call (r := ⟨[],[.word x.word,.noLT,.call x.child x.params,.word [59]],.always⟩)
      (by rw [exit_rules];exact .tail _ (.head _)) (by simp) trivial ?_
    rw [exit_role]
    exact .prior (part := [kw]) (suffix := []) ⟨.word word .done⟩ (.restricted first)
  · refine Reaches.call (r := ⟨[],[.word x.word,.word [59]],.always⟩)
      (by rw [exit_rules];exact .head _) (by simp) trivial ?_
    rw [exit_role]
    exact .prior (part := [kw]) (suffix := []) ⟨.word word .done⟩ (.word rfl)

theorem forced_insertion (x : Exit) (word : kw.text.map Fin.val = x.word)
    (line : t.lineBefore = true)
    (first : Reaches cfg t rest (bindArgs cfg (fun _ => false) args) .other
      [.call x.child x.params] [] role false kind)
    (steps : Steps cfg x.goal args [kw] (t::rest) ts marks rs) :
    ∃ suffix ms, ts = semi :: t :: suffix ∧ marks = true :: false :: ms := by
  cases steps with
  | copy keep _ => exact False.elim (keep (mandatory_exit x word line first))
  | insert => exact ⟨_,_,rfl,rfl⟩

theorem newline_exit (x : Exit) (line : t.lineBefore = true)
    (d : Parse cfg x.goal args (kw::t::rest)) :
    Layout (.exit x) (bindArgs cfg (fun _ => false) args) (root d) none := by
  obtain ⟨arg,layout,guard⟩ := generated (.exit x) d
  cases arg with
  | none => exact layout
  | some n => simp [Guard,sameLine,line] at guard

set_option maxRecDepth 8192

/-- The bare ReturnStatement goal alone does not test Return. The
surrounding Statement rule must be enabled at the actual call. -/
theorem return_enabled (d : Parse cfg .Statement args ts)
    (tag : (root d).children.map Node.symbol = [some .ReturnStatement]) :
    bindArgs cfg (fun _ => false) args .Return = true := by
  cases d with
  | call rule enabled sub _ next =>
    cases next
    change sub.forest.map Node.symbol = _ at tag
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesStatement at rule
    simp only [rulesStatement,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact enabled .Return true (.head _) | cases sub; cases tag

end Ecma262.Runtime.SimpleAudit
