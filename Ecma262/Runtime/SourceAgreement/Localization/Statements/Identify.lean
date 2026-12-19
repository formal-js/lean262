module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Heads

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Heads
open Grammar Layouts Categories Chains Nesting

def asyncTest := [Look.word [Operators.asyncWord],.noLT,.word [funWord]]

def colonTest (t : Token) (ts : Stream) :=
  (stamp t).1 == 0 && Counter.step 0 0 (Counter.label t) == some 0 &&
    ahead [.word [[58]]] ts

def identify : Stream → NT
  | [] => .Finally
  | t :: rest =>
    if start t = .ExpressionStatement then
      if colonTest t rest then .LabelledStatement
      else if ahead asyncTest (t :: rest) then .HoistableDeclaration
      else .ExpressionStatement
    else start t

theorem plain (p : Licensed c nt env ts rest xs) (mem : nt ∈ tracked)
    (single : options nt = [k]) (ne : k ≠ .ExpressionStatement) :
    identify (ts ++ more) = k := by
  obtain ⟨t,_,rfl,h⟩ := lead p mem
  rw [single,List.mem_singleton] at h
  rw [List.cons_append,identify,h,ite_eq_right ne]

theorem exactKind (e : kind w = .exact v) : w = v := by
  have base (x : List Nat) (h : (if ReservedWord.contains x then Categories.Kind.exact x else .ordinary) = .exact v) : x = v := by
    split at h
    · cases h;rfl
    · contradiction
  cases w with
  | nil => exact base _ e
  | cons a s =>
    rw [kind] at e
    split at e
    · exact base _ e
    repeat' first | split at e | contradiction | cases e; rfl

def exprLooks :=
  [[Look.word [[123]]],[.word [funWord]],asyncTest,[.word [classWord]],
    [.word [[108,101,116]],.word [[91]]]]

theorem forbidden (p : Licensed c .ExpressionStatement env ts rest xs) :
    exprLooks.any (fun a => ahead a (ts ++ rest)) = false := by
  obtain ⟨r,m,_,_,d,_⟩ := p
  change r ∈ rulesExpressionStatement at m
  cases List.mem_singleton.mp m
  cases d with
  | look h _ => exact h

theorem admitted (h : exprLooks.any (fun a => ahead a (t :: more)) = false)
    (m : start t ∈ options .Expression) : start t = .ExpressionStatement := by
  have excluded {w : List Nat} (k : [Look.word [w]] ∈ exprLooks) (eq : kind (spellingOf t) = .exact w) : False := by
    have bad := List.any_eq_false.mp h _ k
    have e := exactKind eq
    unfold spellingOf at e
    simp [ahead,e] at bad
  change start t ∈ [NT.BlockStatement,.HoistableDeclaration,.ClassDeclaration,.ExpressionStatement] at m
  unfold start role at m ⊢
  split <;> first
    | rfl
    | exact (excluded (w := [123]) (.head _) (by assumption)).elim
    | exact (excluded (w := funWord) (.tail _ (.head _)) (by assumption)).elim
    | exact (excluded (w := classWord) (.tail _ (.tail _ (.tail _ (.head _)))) (by assumption)).elim
    | rename_i eq; rw [eq] at m; simp at m

theorem colonOff (p : Licensed c .Expression env ts rest xs) (e : ts = t :: tail)
    (word : u.text.map Fin.val = [59]) :
    colonTest t (tail ++ u :: more) = false := by
  subst ts
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp on
  obtain ⟨d,k⟩ := Bool.and_eq_true_iff.mp a
  have h := Counter.complete rfl rfl p
  rw [Counter.walk,beq_iff_eq.mp d,beq_iff_eq.mp k] at h
  cases tail with
  | nil => simp [ahead,word] at b
  | cons v vs =>
    have e : v.text.map Fin.val = [58] := by simpa [ahead] using b
    have no : Counter.step 0 0 (Counter.label v) = none := by rw [Counter.label,e];rfl
    change Counter.walk 0 0 (v :: vs) = some 0 at h
    rw [Counter.walk,no] at h
    contradiction

theorem expression (p : Licensed c .ExpressionStatement env ts rest xs) :
    identify (ts ++ rest) = .ExpressionStatement := by
  have no := forbidden p
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[expr,Atom.word [59]]] at m
  cases List.mem_singleton.mp m
  rw [←p.span] at no ⊢
  unfold expr at h
  cases h with
  | call _ lic more =>
    obtain ⟨t,tail,rfl,k⟩ := lead lic (by decide)
    obtain ⟨u,_,rfl,w,last⟩ := Holes.stripWord more
    cases last
    simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,List.cons_append,
      List.append_assoc] at no ⊢
    have off := List.any_eq_false.mp no asyncTest (.tail _ (.tail _ (.head _)))
    rw [identify,admitted no k,ite_eq_left rfl,colonOff lic rfl w,ite_eq_right off]
    rfl

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Heads
