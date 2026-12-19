module

public import Ecma262.Grammar.ASI
public import Ecma262.Grammar.Labels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SimpleAudit
open Grammar ASI

inductive Exit where
  | brk | cont | ret

def Exit.goal : Exit → NT
  | .brk => .BreakStatement
  | .cont => .ContinueStatement
  | .ret => .ReturnStatement

def Exit.word : Exit → List Nat
  | .brk => [98,114,101,97,107]
  | .cont => [99,111,110,116,105,110,117,101]
  | .ret => [114,101,116,117,114,110]

def Exit.child : Exit → NT
  | .brk | .cont => .LabelIdentifier
  | .ret => .Expression

def Exit.params : Exit → List Argument
  | .brk | .cont => [.pass .Yield,.pass .Await]
  | .ret => [.on .In,.pass .Yield,.pass .Await]

def Exit.rules (x : Exit) : List Rule :=
  [⟨[],[.word x.word,.word [59]],.always⟩,
   ⟨[],[.word x.word,.noLT,.call x.child x.params,.word [59]],.always⟩]

theorem exit_rules (x : Exit) (cfg : Config) : productions cfg x.goal = x.rules := by
  cases x <;> rfl

inductive Goal where
  | empty | expression | debugger | exit (x : Exit)

def Goal.nt : Goal → NT
  | .empty => .EmptyStatement
  | .expression => .ExpressionStatement
  | .debugger => .DebuggerStatement
  | .exit x => x.goal

def debuggerWord : List Nat := [100,101,98,117,103,103,101,114]

def exclusions : List (List Look) :=
  [[.word [[123]]], [.word [[102,117,110,99,116,105,111,110]]],
    [.word [[97,115,121,110,99]],.noLT,.word [[102,117,110,99,116,105,111,110]]],
    [.word [[99,108,97,115,115]]], [.word [[108,101,116]],.word [[91]]]]

/-- The expression lookahead and restricted-production tests are on
the augmented input, before restoration of source spans. -/
def Guard (goal : Goal) (present : Bool) (ts : Grammar.Stream) : Prop :=
  match goal with
  | .expression => exclusions.any (fun a => ahead a ts) = false
  | .exit _ => present = true → sameLine ts.tail = true
  | _ => True

inductive Layout : Goal → Env → Node → Option Node → Prop
  | empty (semi : spelling z = [59]) :
      Layout .empty ρ (.production .EmptyStatement ts ρ [.terminal z]) none
  | expression (expr : child.symbol = some .Expression) (semi : spelling z = [59]) :
      Layout .expression ρ (.production .ExpressionStatement ts ρ [child,.terminal z]) (some child)
  | debugger (kw : spelling w = debuggerWord) (semi : spelling z = [59]) :
      Layout .debugger ρ (.production .DebuggerStatement ts ρ [.terminal w,.terminal z]) none
  | short (x : Exit) (kw : spelling w = x.word) (semi : spelling z = [59]) :
      Layout (.exit x) ρ (.production x.goal ts ρ [.terminal w,.terminal z]) none
  | long (x : Exit) (kw : spelling w = x.word) (arg : child.symbol = some x.child)
      (semi : spelling z = [59]) :
      Layout (.exit x) ρ (.production x.goal ts ρ [.terminal w,child,.terminal z]) (some child)

variable {cfg : Config} {args : List Argument} {ts : Grammar.Stream} {ρ : Env}
    {goal : Goal} {tree y : Node} {arg : Option Node}

set_option maxRecDepth 8192

theorem generated (goal : Goal) (d : Parse cfg goal.nt args ts) :
    ∃ arg, Layout goal (bindArgs cfg (fun _ => false) args) (root d) arg ∧
      Guard goal arg.isSome ts := by
  cases d with
  | call rule _ sub _ next =>
    cases next
    change ∃ arg, Layout goal _ (.production goal.nt _ _ sub.forest) arg ∧ Guard goal arg.isSome _
    generalize _ ++ [] = stream at *
    cases goal with
    | empty =>
      change _ ∈ rulesEmptyStatement at rule
      simp only [rulesEmptyStatement,List.mem_singleton] at rule
      cases rule
      cases sub; rename_i semi last; cases last
      exact ⟨_,.empty (by simp [spelling,semi]),trivial⟩
    | expression =>
      change _ ∈ rulesExpressionStatement at rule
      simp only [rulesExpressionStatement,List.mem_singleton] at rule
      cases rule
      cases sub with
      | look allowed expr =>
        cases expr with
        | call _ _ _ _ endToken =>
          cases endToken with
          | word semi last =>
            cases last
            exact ⟨_,.expression rfl (by simp [spelling,semi]),allowed⟩
    | debugger =>
      change _ ∈ rulesDebuggerStatement at rule
      simp only [rulesDebuggerStatement,List.mem_singleton] at rule
      cases rule
      cases sub; rename_i kw tail; cases tail; rename_i semi last; cases last
      exact ⟨_,.debugger (by simp [spelling,kw,debuggerWord]) (by simp [spelling,semi]),trivial⟩
    | exit x =>
      change _ ∈ productions cfg x.goal at rule
      rw [exit_rules] at rule
      simp only [Exit.rules,List.mem_cons,List.not_mem_nil,or_false] at rule
      rcases rule with rfl|rfl
      all_goals cases sub; rename_i kw tail
      · cases tail; rename_i semi last; cases last
        exact ⟨_,.short x (by simp [spelling,kw]) (by simp [spelling,semi]),by simp [Guard]⟩
      · cases tail with
        | noLT line next =>
          cases next with
          | call _ _ _ _ close =>
            cases close with
            | word semi last =>
              cases last
              exact ⟨_,.long x (by simp [spelling,kw]) rfl (by simp [spelling,semi]),fun _ => line⟩

private theorem below {xs : List Node} (goal : Goal)
    (proof : Refines cfg (.production goal.nt ts ρ xs) y) :
    ∃ ys, y = .production goal.nt ts ρ ys ∧ RefinesChildren cfg xs ys := by
  have unchanged : RefinesChildren cfg xs xs := by
    clear proof
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons .unchanged ih
  rcases goal with _|_|_|(_|_|_)
  all_goals
    cases proof with
    | unchanged => exact ⟨_,rfl,unchanged⟩
    | production sub => exact ⟨_,rfl,sub⟩
    | assignment _ _ whereUsed => simp [Supplemental.assignmentContext,Goal.nt,Exit.goal] at whereUsed

theorem Layout.refined (layout : Layout goal ρ tree arg) (proof : Refines cfg tree y)
    (mask : List Bool) :
    ∃ other, Layout goal ρ (restoreSpans mask y) other ∧ other.isSome = arg.isSome := by
  cases layout with
  | empty semi =>
    obtain ⟨_,rfl,steps⟩ := below .empty proof
    cases steps with | cons s last => cases s; cases last; exact ⟨_,.empty semi,rfl⟩
  | expression tag semi =>
    obtain ⟨_,rfl,steps⟩ := below .expression proof
    cases steps with
    | cons sub last =>
      cases last with
      | cons s done =>
        cases s; cases done
        exact ⟨_,.expression ((Ecma262.Grammar.ASI.restoreSpans_symbol mask _).trans (sub.symbol.symm.trans tag)) semi,rfl⟩
  | debugger kw semi =>
    obtain ⟨_,rfl,steps⟩ := below .debugger proof
    cases steps with
    | cons first last =>
      cases first; cases last with
      | cons s done => cases s; cases done; exact ⟨_,.debugger kw semi,rfl⟩
  | short x kw semi =>
    obtain ⟨_,rfl,steps⟩ := below (.exit x) proof
    cases steps with
    | cons first last =>
      cases first; cases last with
      | cons s done => cases s; cases done; exact ⟨_,.short x kw semi,rfl⟩
  | @long w child z ρ ts x kw tag semi =>
    obtain ⟨_,rfl,steps⟩ := below (.exit x) proof
    cases steps with
    | cons first tail =>
      cases first; cases tail with
      | cons sub last =>
        cases last with
        | cons s done =>
          cases s; cases done
          exact ⟨_,.long x kw ((Ecma262.Grammar.ASI.restoreSpans_symbol (mask.drop w.length) _).trans
            (sub.symbol.symm.trans tag)) semi,rfl⟩

theorem from_text (goal : Goal) (text : RefinedText cfg goal.nt args source tree) :
    ∃ arg, Layout goal (bindArgs cfg (fun _ => false) args) tree arg ∧
      ∃ original tokens marks, ∃ d : Parse cfg goal.nt args tokens,
        Steps cfg goal.nt args [] original tokens marks (roles .other d) ∧
        tree.span = original ∧ Guard goal arg.isSome tokens := by
  cases text with
  | parsed _ parse steps refinement =>
    obtain ⟨_,layout,guard⟩ := generated goal parse
    obtain ⟨arg,new,eq⟩ := layout.refined refinement.refines _
    exact ⟨arg,new,_,_,_,parse,steps,restored_root parse steps refinement.refines,eq.symm ▸ guard⟩

end Ecma262.Runtime.SimpleAudit
