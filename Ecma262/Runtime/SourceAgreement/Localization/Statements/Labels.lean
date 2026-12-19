module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Identify

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Heads
open Grammar Layouts Categories Chains Nesting

theorem labelIdentifier (p : Licensed c .LabelIdentifier env ts rest xs) :
    ∃ t, ts = [t] ∧ start t = .ExpressionStatement ∧
      (stamp t).1 = 0 ∧ Counter.step 0 0 (Counter.label t) = some 0 := by
  obtain ⟨t,tail,rfl,m⟩ := lead p (by decide)
  have len := p.width_one rfl
  cases tail <;> simp at len
  have eq : start t = .ExpressionStatement := List.mem_singleton.mp m
  have balance := (summary p rfl).balance
  rw [cons] at balance
  change (stamp t).1 + 0 = 0 at balance
  refine ⟨_,rfl,eq,by omega,?_⟩
  obtain ⟨_,mem,h⟩ := layout rfl p
  change _ ∈ [[Atom.call .Identifier []],[.word Operators.generatorWord],[.word Prefixes.waiting]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have s := p.span
  rcases mem with rfl|rfl|rfl
  · cases h with
    | call _ lic more =>
      cases more
      obtain ⟨_,rfl,k⟩ := identifier lic
      cases (List.cons.inj s).1
      rw [Counter.label,k]
      rfl
  all_goals
    obtain ⟨_,_,rfl,w,more⟩ := Holes.stripWord h
    cases more
    cases (List.cons.inj s).1
    rw [Counter.label,w]
    rfl

theorem labelled (p : Licensed c .LabelledStatement env ts rest xs) :
    identify (ts ++ more) = .LabelledStatement := by
  obtain ⟨_,mem,f⟩ := layout rfl p
  change _ ∈ [[Atom.call .LabelIdentifier Holes.args,.word [58],.call .LabelledItem yAr]] at mem
  rw [←p.span]
  cases List.mem_singleton.mp mem
  cases f with
  | call _ lic next =>
    obtain ⟨t,rfl,m,d,k⟩ := labelIdentifier lic
    obtain ⟨u,_,rfl,w,_⟩ := Holes.stripWord next
    simp only [List.flatMap_cons,Node.span,List.nil_append,List.cons_append,identify,
      m,colonTest,d,k,ahead,w]
    rfl

theorem noColon (p : Licensed c nt env ts rest xs) (m : nt ∈ tracked)
    (no : (options nt).contains .LabelledStatement = false) :
    ∃ t tail, ts = t :: tail ∧ t.text.map Fin.val ≠ [58] := by
  obtain ⟨t,_,rfl,k⟩ := lead p m
  refine ⟨t,_,rfl,fun e => ?_⟩
  rw [start,spellingOf,e] at k
  exact Bool.false_ne_true (no.symm.trans (List.contains_iff_mem.mpr k))

theorem ordinary (a : start t = .ExpressionStatement) (b : t.text.map Fin.val ≠ Operators.asyncWord)
    (d : u.text.map Fin.val ≠ [58]) : identify (t :: u :: rest) = .ExpressionStatement := by
  simp [identify,a,colonTest,ahead,asyncTest,b,d]

theorem letConst (p : Licensed c .LetOrConst env ts rest xs) :
    ∃ t, ts = [t] ∧ start t = .ExpressionStatement ∧ t.text.map Fin.val ≠ Operators.asyncWord := by
  obtain ⟨_,mem,h⟩ := layout rfl p
  change _ ∈ [[Atom.word [108,101,116]],[.word [99,111,110,115,116]]] at mem
  rw [←p.span]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  all_goals
    obtain ⟨t,_,rfl,w,more⟩ := Holes.stripWord h
    cases more
    exact ⟨t,rfl,by rw [start,spellingOf,w];rfl,by rw [w];decide⟩

theorem lex (p : Licensed c .LexicalDeclaration env ts rest xs) :
    identify (ts ++ more) = .ExpressionStatement := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.call .LetOrConst [],.call .BindingList
       [.pass .In,.pass .Yield,.pass .Await,.on .Pattern],.word [59]],
     [.call .UsingDeclaration [.pass .In,.pass .Yield,.pass .Await]],
     [.call .AwaitUsingDeclaration [.pass .In,.pass .Yield]]] at m
  rw [←p.span]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases h with
    | call _ letp tail =>
      obtain ⟨_,rfl,a,b⟩ := letConst letp
      cases tail with
      | call _ bind _ =>
        obtain ⟨_,_,rfl,d⟩ := noColon bind (by decide) rfl
        exact ordinary a b d
  · cases h with
    | call _ lic _ =>
      obtain ⟨_,mem,head⟩ := layout rfl lic
      change _ ∈ [[Atom.word [117,115,105,110,103],.call .BindingList
        [.pass .In,.pass .Yield,.pass .Await,.off .Pattern],.word [59]]] at mem
      cases List.mem_singleton.mp mem
      rw [List.flatMap_cons,Node.span,←lic.span]
      obtain ⟨t,_,rfl,w,head⟩ := Holes.stripWord head
      cases head with
      | call _ bind _ =>
        obtain ⟨_,_,rfl,d⟩ := noColon bind (by decide) rfl
        exact ordinary (t := t) (by rw [start,spellingOf,w];rfl) (by rw [w];decide) d
  · cases h with
    | call _ lic _ =>
      obtain ⟨_,mem,head⟩ := layout rfl lic
      change _ ∈ [[Atom.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead [.pass .Yield],
        .call .BindingList [.pass .In,.pass .Yield,.on .Await,.off .Pattern],.word [59]]] at mem
      cases List.mem_singleton.mp mem
      rw [List.flatMap_cons,Node.span,←lic.span]
      cases head with
      | call _ cover _ =>
        obtain ⟨_,mem,f⟩ := layout rfl cover
        change _ ∈ [[Atom.word Prefixes.waiting,.call .UnaryExpression [.pass .Yield,.on .Await]]] at mem
        cases List.mem_singleton.mp mem
        rw [List.flatMap_cons,Node.span,←cover.span]
        obtain ⟨t,_,rfl,w,f⟩ := Holes.stripWord f
        cases f with
        | call _ unary _ =>
          obtain ⟨_,_,rfl,d⟩ := noColon unary (by decide) rfl
          exact ordinary (t := t) (by rw [start,spellingOf,w];rfl) (by rw [w];decide) d

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Heads
