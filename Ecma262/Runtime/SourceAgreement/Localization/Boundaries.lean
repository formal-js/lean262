module

public import Ecma262.Runtime.SourceAgreement.Localization.Balance

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar

/-- A nonterminal may be followed by other tokens in a supplemental
parse. Keep that suffix fixed, including all lookahead it supplies. -/
def Stable (c : Config) (whole : Stream) (nt : NT) (args : List Argument) :=
  ∀ {ρ ts rest}, Interval whole ts →
    ∀ d e : Derivation c (productions c) ρ [.call nt args] ts rest,
      d.forest = e.forest

/-- Uniqueness for the remainder of a production at the end of the
supplemental parse. -/
def Tail (c : Config) (whole : Stream) (body : List Atom) :=
  ∀ {ρ ts}, Interval whole ts →
    ∀ d e : Derivation c (productions c) ρ body ts [],
      d.forest = e.forest

theorem Stable.tail (det : Stable c w nt args) : Tail c w [.call nt args] :=
  fun region d e => det region d e

theorem Interval.right (ok : Interval w (a ++ b)) : Interval w b :=
  ok.trans ⟨a,[],by simp⟩

theorem Tail.empty : Tail c w [] := by
  intro ρ ts _ d e
  cases d
  cases e
  rfl

theorem Tail.word (det : Tail c w body) : Tail c w (.word text :: body) := by
  intro ρ ts region d e
  cases d with
  | word _ d =>
    cases e with
    | word _ e =>
      rename_i t _ _
      exact congrArg (List.cons _) (det (region.trans ⟨[t],[],by simp⟩) d e)

theorem Tail.noLT (det : Tail c w body) : Tail c w (.noLT :: body) := by
  intro ρ ts region d e
  cases d with
  | noLT _ d =>
    cases e with
    | noLT _ e => exact det region d e

private theorem expand (d : Derivation c (productions c) ρ [.call nt args] ts []) :
    ∃ r ∈ productions c nt,
      ∃ child : Derivation c (productions c) (bindArgs c ρ args) r.rhs ts [],
        d.forest = [.production nt ts (bindArgs c ρ args) child.forest] := by
  cases d with
  | call mem _ child _ done =>
    cases done
    refine ⟨_,mem,child,?_⟩
    simp only [Derivation.forest,List.append_nil]

theorem Tail.rule (one : productions c nt = [r]) (det : Tail c w r.rhs) :
    Tail c w [.call nt args] := by
  intro ρ ts region d e
  obtain ⟨a,ha,p,hp⟩ := expand d
  obtain ⟨b,hb,q,hq⟩ := expand e
  rw [one,List.mem_singleton] at ha hb
  subst a b
  rw [hp,hq,det region p q]

theorem Tail.unique (det : Tail c w [.call nt args]) (region : Interval w ts) :
    UniqueGoal c nt args ts := by
  have single (p : Parse c nt args ts) : p.forest = [root p] := by
    cases p with
    | call _ _ _ _ done =>
      cases done
      simp only [Derivation.forest,root,List.append_nil]
  intro p q
  have eq := det region p q
  rw [single p,single q] at eq
  exact (List.cons.inj eq).1

/-- Separate the first call, keeping every side condition on both
derivations. The child call sees exactly its original lookahead. -/
private theorem cut
    (d : Derivation c (productions c) ρ (.call nt args :: body) ts []) :
    ∃ rest, ∃ child : Derivation c (productions c) ρ [.call nt args] ts rest,
      ∃ tail : Derivation c (productions c) ρ body rest [],
        d.forest = child.forest ++ tail.forest := by
  cases d with
  | call mem enabled sub check next =>
    exact ⟨_,.call mem enabled sub check .done,next,rfl⟩

private theorem concat
    (first : Stable c w nt args) (second : Tail c w body)
    (split : ∀ {ρ ts left right},
      Derivation c (productions c) ρ [.call nt args] ts left →
      Derivation c (productions c) ρ [.call nt args] ts right →
      Derivation c (productions c) ρ body left [] →
      Derivation c (productions c) ρ body right [] → left = right) :
    Tail c w (.call nt args :: body) := by
  intro ρ ts region d e
  obtain ⟨left,p,u,hp⟩ := cut d
  obtain ⟨right,q,v,hq⟩ := cut e
  obtain rfl := split p q u v
  obtain ⟨before,eq⟩ := p.suffix
  rw [hp,hq,first region p q,second ((eq ▸ region : Interval w (before ++ left)).right) u v]

theorem Stable.finalWord (first : Stable c w nt args) (text : List Nat) :
    Tail c w [.call nt args,.word text] := by
  apply concat first Tail.empty.word
  intro ρ ts left right p q u v
  cases u with
  | word _ done =>
    cases done
    cases v with
    | word _ done =>
      cases done
      obtain ⟨a,h⟩ := p.suffix
      obtain ⟨b,k⟩ := q.suffix
      have same := h.symm.trans k
      have len := congrArg List.length same
      simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at len
      exact List.append_inj_right same len

theorem Stable.beforeArguments (syn : LexicalAudit.syntactic nt = true)
    (first : Stable c w nt args) (second : Tail c w [.call .Arguments actual]) :
    Tail c w [.call nt args,.call .Arguments actual] := by
  apply concat first second
  intro ρ ts left right p q u v
  obtain ⟨a,h⟩ := p.suffix
  obtain ⟨b,k⟩ := q.suffix
  have x : Parens.walk 0 a = some 0 := Parens.balanced syn (h ▸ p) 0
  have y : Parens.walk 0 b = some 0 := Parens.balanced syn (k ▸ q) 0
  exact (Parens.split_unique x y (Parens.arguments u) (Parens.arguments v)
    (h.symm.trans k)).2


private theorem start (first : ∀ r ∈ productions c nt, ∃ tail, r.rhs = .word text :: tail)
    (d : Derivation c (productions c) ρ [.call nt args] ts []) :
    ∃ t rest, ts = t :: rest ∧ t.text.map Fin.val = text := by
  obtain ⟨r,mem,p,_⟩ := expand d
  obtain ⟨tail,eq⟩ := first r mem
  rw [eq] at p
  cases p with
  | word h _ => exact ⟨_,_,rfl,h⟩

private theorem exclusive
    (p : Derivation c (productions c) ρ [.call .ObjectAssignmentPattern args] ts [])
    (q : Derivation c (productions c) ρ [.call .ArrayAssignmentPattern args] ts []) : False := by
  have obj : ∀ r ∈ productions c .ObjectAssignmentPattern, ∃ tail, r.rhs = .word [123] :: tail := by
    change ∀ r ∈ rulesObjectAssignmentPattern, _
    intro r mem
    simp only [rulesObjectAssignmentPattern,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  have arr : ∀ r ∈ productions c .ArrayAssignmentPattern, ∃ tail, r.rhs = .word [91] :: tail := by
    change ∀ r ∈ rulesArrayAssignmentPattern, _
    intro r mem
    simp only [rulesArrayAssignmentPattern,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  obtain ⟨t,us,rfl,h⟩ := start obj p
  obtain ⟨s,vs,eq,k⟩ := start arr q
  cases eq
  cases h.symm.trans k

theorem assignmentPattern
    (obj : Tail c w [.call .ObjectAssignmentPattern [.pass .Yield,.pass .Await]])
    (arr : Tail c w [.call .ArrayAssignmentPattern [.pass .Yield,.pass .Await]]) :
    Tail c w [.call .AssignmentPattern args] := by
  intro ρ ts region d e
  obtain ⟨a,ha,p,hp⟩ := expand d
  obtain ⟨b,hb,q,hq⟩ := expand e
  change a ∈ rulesAssignmentPattern at ha
  change b ∈ rulesAssignmentPattern at hb
  simp only [rulesAssignmentPattern,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [hp,hq,obj region p q]
  · exact (exclusive p q).elim
  · exact (exclusive q p).elim
  · rw [hp,hq,arr region p q]

/-- This supplemental goal has no variable-width components. -/
theorem awaitUsing (c : Config) (w : Stream) (args : List Argument) :
    Tail c w [.call .AwaitUsingDeclarationHead args] := by
  apply Tail.rule (r := ⟨[],[.word [97,119,97,105,116],.noLT,.word [117,115,105,110,103]],.always⟩) rfl
  exact Tail.word (Tail.noLT (Tail.word Tail.empty))

theorem parens
    (expr : Stable c w .Expression [.on .In,.pass .Yield,.pass .Await]) :
    Tail c w [.call .ParenthesizedExpression args] := by
  apply Tail.rule (r := ⟨[],[.word [40],.call .Expression [.on .In,.pass .Yield,.pass .Await],
    .word [41]],.always⟩) rfl
  exact Tail.word (expr.finalWord [41])

theorem call
    (member : Stable c w .MemberExpression [.pass .Yield,.pass .Await])
    (argsDet : Tail c w [.call .Arguments [.pass .Yield,.pass .Await]]) :
    Tail c w [.call .CallMemberExpression args] := by
  apply Tail.rule (r := ⟨[],[.call .MemberExpression [.pass .Yield,.pass .Await],
    .call .Arguments [.pass .Yield,.pass .Await]],.always⟩) rfl
  exact member.beforeArguments rfl argsDet

theorem awaitExpr
    (unary : Tail c w [.call .UnaryExpression [.pass .Yield,.on .Await]]) :
    Tail c w [.call .AwaitExpression args] := by
  apply Tail.rule (r := ⟨[],[.word [97,119,97,105,116],.call .UnaryExpression
    [.pass .Yield,.on .Await]],.always⟩) rfl
  exact unary.word

theorem arrow
    (formal : Stable c w .UniqueFormalParameters [.pass .Yield,.pass .Await]) :
    Tail c w [.call .ArrowFormalParameters args] := by
  apply Tail.rule (r := ⟨[],[.word [40],.call .UniqueFormalParameters [.pass .Yield,.pass .Await],
    .word [41]],.always⟩) rfl
  exact Tail.word (formal.finalWord [41])

theorem asyncArrow
    (formal : Stable c w .UniqueFormalParameters [.pass .Yield,.pass .Await]) :
    Tail c w [.call .AsyncArrowHead args] := by
  apply Tail.rule (r := ⟨[],[.word [97,115,121,110,99],.noLT,
    .call .ArrowFormalParameters [.off .Yield,.on .Await]],.always⟩) rfl
  exact Tail.word (Tail.noLT (arrow formal))


inductive Operand : NT → List Argument → Prop
  | expression : Operand .Expression [.on .In,.pass .Yield,.pass .Await]
  | formal : Operand .UniqueFormalParameters [.pass .Yield,.pass .Await]
  | member : Operand .MemberExpression [.pass .Yield,.pass .Await]
  | arguments : Operand .Arguments [.pass .Yield,.pass .Await]
  | unary : Operand .UnaryExpression [.pass .Yield,.on .Await]
  | object : Operand .ObjectAssignmentPattern [.pass .Yield,.pass .Await]
  | array : Operand .ArrayAssignmentPattern [.pass .Yield,.pass .Await]

/-- A disagreement strictly below the supplemental rule, on exactly
the same consumed token interval, with the same suffix, parameters,
and enclosing parameter environment. -/
def OperandFork (c : Config) (w : Stream) : Prop :=
  ∃ nt args, Operand nt args ∧ ∃ ρ ts rest, Interval w ts ∧
    ∃ p q : Derivation c (productions c) ρ [.call nt args] ts rest,
      p.forest ≠ q.forest

theorem supplements (noFork : ¬OperandFork c w) : UniqueSupplements c w := by
  have det : ∀ {nt args}, Operand nt args → Stable c w nt args := by
    intro nt args op ρ ts rest region p q
    exact Classical.byContradiction fun h => noFork ⟨nt,args,op,ρ,ts,rest,region,p,q,h⟩
  intro span i nt args allowed
  apply Tail.unique _ i
  cases allowed with
  | parens => exact parens (det .expression)
  | call => exact call (det .member) (Stable.tail (det .arguments))
  | awaited => exact awaitExpr (Stable.tail (det .unary))
  | arrow => exact arrow (det .formal)
  | asyncArrow => exact asyncArrow (det .formal)
  | declaration => exact awaitUsing c w _
  | assignment => exact assignmentPattern (Stable.tail (det .object)) (Stable.tail (det .array))

theorem SupplementalFork.operand (fork : SupplementalFork c w) : OperandFork c w := by
  exact Classical.byContradiction fun h => (supplemental_iff.mp fork) (supplements h)

end Ecma262.Runtime.SourceAgreement.Localization
