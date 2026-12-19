module

public import Ecma262.Grammar.Tree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayLiteralAudit
open Grammar

/-- Each operand retains the actual AssignmentExpression and its template
site path. An elision carries the number of commas *after* the first. -/
structure OperandSite where
  tree : Node
  path : List Nat
  assignment : tree.symbol = some .AssignmentExpression

inductive Slot where
  | holes (extra : Nat)
  | single (site : OperandSite)
  | spread (site : OperandSite)

inductive Elision : Node → Nat → Prop where
  | one (comma : spelling c = [44]) :
    Elision (.production .Elision ts ρ [.terminal c]) 0
  | next (left : Elision node n) (comma : spelling c = [44]) :
    Elision (.production .Elision ts ρ [node,.terminal c]) (n+1)

inductive Item : Node → List Nat → Slot → Prop where
  | single (ok : x.symbol = some .AssignmentExpression) :
    Item x path (.single ⟨x,path,ok⟩)
  | spread (ellipsis : spelling e = [46,46,46]) (ok : x.symbol = some .AssignmentExpression) :
    Item (.production .SpreadElement ts ρ [.terminal e,x]) path (.spread ⟨x,1::path,ok⟩)

inductive Elements : Node → List Nat → List Slot → Prop where
  | first (item : Item x (0::path) a) :
    Elements (.production .ElementList ts ρ [x]) path [a]
  | start (gap : Elision g n) (item : Item x (1::path) a) :
    Elements (.production .ElementList ts ρ [g,x]) path [.holes n,a]
  | more (prior : Elements left (0::path) xs) (comma : spelling c = [44])
      (item : Item x (2::path) a) :
    Elements (.production .ElementList ts ρ [left,.terminal c,x]) path (xs ++ [a])
  | middle (prior : Elements left (0::path) xs) (comma : spelling c = [44])
      (gap : Elision g n) (item : Item x (3::path) a) :
    Elements (.production .ElementList ts ρ [left,.terminal c,g,x]) path
      (xs ++ [.holes n] ++ [a])

inductive Layout : Node → List Nat → List Slot → Prop where
  | empty (lb : spelling l = [91]) (rb : spelling u = [93]) :
    Layout (.production .ArrayLiteral ts ρ [.terminal l,.terminal u]) path []
  | holes (lb : spelling l = [91]) (gap : Elision g n) (rb : spelling u = [93]) :
    Layout (.production .ArrayLiteral ts ρ [.terminal l,g,.terminal u]) path [.holes n]
  | list (lb : spelling l = [91]) (items : Elements x (1::path) xs)
      (rb : spelling u = [93]) :
    Layout (.production .ArrayLiteral ts ρ [.terminal l,x,.terminal u]) path xs
  | trailing (lb : spelling l = [91]) (items : Elements x (1::path) xs)
      (comma : spelling c = [44]) (rb : spelling u = [93]) :
    Layout (.production .ArrayLiteral ts ρ [.terminal l,x,.terminal c,.terminal u]) path xs
  | endGap (lb : spelling l = [91]) (items : Elements x (1::path) xs)
      (comma : spelling c = [44]) (gap : Elision g n) (rb : spelling u = [93]) :
    Layout (.production .ArrayLiteral ts ρ [.terminal l,x,.terminal c,g,.terminal u]) path
      (xs ++ [.holes n])

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem elision (rule : r ∈ productions cfg .Elision)
    (d : Derivation cfg (productions cfg) ρ atoms tokens rest) (eq : atoms = r.rhs) (ts : Stream) :
    ∃ n, Elision (.production .Elision ts ρ d.forest) n := by
  change r ∈ rulesElision at rule
  induction d generalizing r ts
  all_goals simp only [rulesElision,List.mem_cons,List.not_mem_nil,or_false] at rule
  case word c next _ =>
    rcases rule with rfl | rfl <;> cases eq
    cases next
    exact ⟨_,.one (by simp [spelling,c])⟩
  case call rule' _ _ _ more ih _ =>
    rcases rule with rfl | rfl <;> cases eq
    obtain ⟨_,left⟩ := ih rfl _ rule'
    cases more with
    | word c next =>
      cases next
      exact ⟨_,.next left (by simp [spelling,c])⟩
  all_goals rcases rule with rfl | rfl <;> cases eq

private theorem spread (rule : r ∈ productions cfg .SpreadElement)
    (d : Derivation cfg (productions cfg) ρ r.rhs tokens rest) (ts : Stream) (path : List Nat) :
    ∃ a, Item (.production .SpreadElement ts ρ d.forest) path a := by
  change r ∈ rulesSpreadElement at rule
  cases List.mem_singleton.mp rule
  cases d with
  | word e after =>
    cases after with
    | call _ _ _ _ next =>
      cases next
      exact ⟨_,.spread (by simp [spelling,e]) rfl⟩

private theorem lastItem (kind : nt = NT.AssignmentExpression ∨ nt = NT.SpreadElement)
    (d : Derivation cfg (productions cfg) ρ [.call nt args] tokens rest) (path : List Nat) :
    ∃ x a, d.forest = [x] ∧ Item x path a := by
  cases d with
  | call rule _ sub _ next =>
    cases next
    rcases kind with rfl | rfl
    · exact ⟨_,_,rfl,.single rfl⟩
    · obtain ⟨a,item⟩ := spread rule sub _ path
      exact ⟨_,a,rfl,item⟩

private theorem elements (rule : r ∈ productions cfg .ElementList)
    (d : Derivation cfg (productions cfg) ρ atoms tokens rest) (eq : atoms = r.rhs)
    (ts : Stream) (path : List Nat) :
    ∃ xs, Elements (.production .ElementList ts ρ d.forest) path xs := by
  change r ∈ rulesElementList at rule
  induction d generalizing r ts path
  all_goals simp only [rulesElementList,List.mem_cons,List.not_mem_nil,or_false] at rule
  case skip next _ =>
    rcases rule with rfl | rfl | rfl | rfl <;> cases eq
    all_goals
      obtain ⟨_,_,eq,item⟩ := lastItem (by first | exact .inl rfl | exact .inr rfl) next (0::path)
      simp only [Derivation.forest,eq]
      exact ⟨_,.first item⟩
  case take next _ =>
    rcases rule with rfl | rfl | rfl | rfl <;> cases eq
    all_goals
      cases next with
      | call rule' _ sub _ rest =>
        obtain ⟨_,gap⟩ := elision rule' sub rfl _
        obtain ⟨_,_,eq,item⟩ := lastItem (by first | exact .inl rfl | exact .inr rfl) rest (1::path)
        simp only [Derivation.forest,eq]
        exact ⟨_,.start gap item⟩
  case call rule' _ _ _ more ih _ =>
    rcases rule with rfl | rfl | rfl | rfl <;> cases eq
    all_goals
      obtain ⟨_,left⟩ := ih rfl _ (0::path) rule'
      cases more with
      | word c after =>
        cases after with
        | skip next =>
          obtain ⟨_,_,eq,item⟩ := lastItem (by first | exact .inl rfl | exact .inr rfl) next (2::path)
          simp only [Derivation.forest,eq]
          exact ⟨_,.more left (by simp [spelling,c]) item⟩
        | take next =>
          cases next with
          | call rule'' _ sub _ rest =>
            obtain ⟨_,gap⟩ := elision rule'' sub rfl _
            obtain ⟨_,_,eq,item⟩ := lastItem (by first | exact .inl rfl | exact .inr rfl) rest (3::path)
            simp only [Derivation.forest,eq]
            exact ⟨_,.middle left (by simp [spelling,c]) gap item⟩
  all_goals rcases rule with rfl | rfl | rfl | rfl <;> cases eq

private theorem array (rule : r ∈ productions cfg .ArrayLiteral)
    (sub : Derivation cfg (productions cfg) ρ r.rhs tokens rest) (ts : Stream) (path : List Nat) :
    ∃ xs, Layout (.production .ArrayLiteral ts ρ sub.forest) path xs := by
  change _ ∈ rulesArrayLiteral at rule
  simp only [rulesArrayLiteral,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl | rfl | rfl
  · cases sub with
    | word l after =>
      cases after with
      | skip next =>
        cases next with
        | word u done =>
          cases done
          exact ⟨_,.empty (by simp [spelling,l]) (by simp [spelling,u])⟩
      | take next =>
        cases next with
        | call rule _ body _ next =>
          obtain ⟨_,gap⟩ := elision rule body rfl _
          cases next with
          | word u done =>
            cases done
            exact ⟨_,.holes (by simp [spelling,l]) gap (by simp [spelling,u])⟩
  · cases sub with
    | word l after =>
      cases after with
      | call rule _ body _ next =>
        obtain ⟨_,items⟩ := elements rule body rfl _ (1::path)
        cases next with
        | word u done =>
          cases done
          exact ⟨_,.list (by simp [spelling,l]) items (by simp [spelling,u])⟩
  · cases sub with
    | word l after =>
      cases after with
      | call rule _ body _ next =>
        obtain ⟨_,items⟩ := elements rule body rfl _ (1::path)
        cases next with
        | word c rest =>
          cases rest with
          | skip next =>
            cases next with
            | word u done =>
              cases done
              exact ⟨_,.trailing (by simp [spelling,l]) items (by simp [spelling,c])
                (by simp [spelling,u])⟩
          | take next =>
            cases next with
            | call ruleGap _ bodyGap _ next =>
              obtain ⟨_,gap⟩ := elision ruleGap bodyGap rfl _
              cases next with
              | word u done =>
                cases done
                exact ⟨_,.endGap (by simp [spelling,l]) items (by simp [spelling,c]) gap
                  (by simp [spelling,u])⟩

theorem generated (d : Parse cfg .ArrayLiteral params tokens) (path : List Nat) :
    ∃ xs, Layout (root d) path xs := by
  cases d with
  | call rule _ sub _ done =>
    cases done
    exact array rule sub _ path

end Ecma262.Runtime.ArrayLiteralAudit
