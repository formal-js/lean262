module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Spine

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar Layouts Categories Nesting Enclosure

theorem Payload.word (eq : spellingOf t = w)
    (zero : (physical w).1 = 0) (role : fromKind (kind w) = form)
    (nomark : w ≠ optional) (nobrace : w ≠ [123]) :
    Payload [t] form := by
  have ok : (stamp t).1 = 0 := by change (physical (spellingOf t)).1 = 0; rw [eq];exact zero
  refine ⟨one t ok,?_⟩
  intro u tail e
  cases e
  rw [eq]
  exact ⟨role,nomark,nobrace⟩

theorem Payload.lexeme {nt : NT} (p : Parse c nt [] (input t.text))
    (cat : TokenCategory nt) (balance : (lexical nt).1 = 0)
    (roles : (possibilities nt).all (fun x => decide (fromKind x = f)))
    (notOp : (possibilities nt).contains (kind optional) = false)
    (notBrace : (possibilities nt).contains (kind [123]) = false) :
    Payload [t] f := by
  have syn : LexicalAudit.syntaxAtoms (.token nt []) := by
    simp only [TokenCategory,List.mem_cons,List.not_mem_nil,or_false] at cat
    rcases cat with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have k := Categories.member cat p
  refine Payload.word rfl ((congrArg Prod.fst (lexical_sound syn p)).trans balance)
    (of_decide_eq_true (List.all_eq_true.mp roles _ k)) ?_ ?_
  · intro e
    unfold spellingOf at e
    rw [e] at k
    exact Bool.noConfusion (notOp.symm.trans (List.contains_iff_mem.mpr k))
  · intro e
    unfold spellingOf at e
    rw [e] at k
    exact Bool.noConfusion (notBrace.symm.trans (List.contains_iff_mem.mpr k))

theorem Payload.identifier (p : Parse c .IdentifierName [] (input t.text)) :
    Payload [t] .name := lexeme p (by unfold TokenCategory;decide) rfl (by decide +kernel) rfl rfl

theorem Payload.privateField (p : Parse c .PrivateIdentifier [] (input t.text)) :
    Payload [t] .privateName := lexeme p (by unfold TokenCategory;decide) rfl (by decide) rfl rfl


theorem Payload.arguments (p : Licensed c .Arguments env ts rest xs) :
    Payload ts .arguments := by
  refine ⟨⟨intact p rfl (n := 0) rfl,(summary p rfl).balance⟩,?_⟩
  obtain ⟨_,m,h⟩ := layout rfl p
  have begins : (rows c .Arguments).all (fun row => row.head? == some (.word [40])) := rfl
  have first := beq_iff_eq.mp (List.all_eq_true.mp begins _ m)
  obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp first
  obtain ⟨t,_,rfl,k,_⟩ := Holes.stripWord h
  rw [←p.span]
  intro u tail eq
  cases eq
  change spellingOf t = [40] at k
  rw [k]
  decide

def indexSlots := [Atom.word [91],.call .Expression [.on .In,.pass .Yield,.pass .Await],.word [93]]

theorem Payload.index (p : Fits c env indexSlots xs) :
    Payload (xs.flatMap Node.span) .index := by
  have whole := whole p (n := 0) rfl
  unfold indexSlots at p
  obtain ⟨t,_,rfl,k,h⟩ := Holes.stripWord p
  cases h with
  | call s lic more =>
    obtain ⟨u,_,rfl,l,h⟩ := Holes.stripWord more
    cases h
    refine ⟨⟨whole,?_⟩,?_⟩
    · simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil,List.cons_append,
        List.nil_append,cons,add,(summary lic s).balance,stamp,k,l]
      rfl
    · intro v tail eq
      cases eq
      change spellingOf t = [91] at k
      rw [k]
      decide

private theorem substitution (p : Licensed c .SubstitutionTemplate env ts rest xs) :
    Payload ts .template := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.token .TemplateHead [],.call .Expression [.on .In,.pass .Yield,.pass .Await],
      .call .TemplateSpans Holes.args]] at m
  cases List.mem_singleton.mp m
  cases h with
  | @token _ _ _ _ t _ a =>
    cases a with
    | call s lic b =>
      cases b with
      | call s' lic' end' =>
        cases end'
        cases (p.children rfl).head with
        | token cat parsed =>
          have sp : (stamp t).1 = 1 :=
            congrArg Prod.fst (lexical_sound (nt := .TemplateHead) (args := []) (by decide) parsed)
          have member := Categories.member cat parsed
          have label : kind (spellingOf t) = .templateHead := List.mem_singleton.mp member
          have full : depth ts = 0 := (summary p rfl).balance
          refine ⟨⟨?_,full⟩,?_⟩ <;> rw [←p.span]
          · simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
            exact pair sp ((nonnegative s lic).append (nonnegative s' lic') (summary lic s).balance)
          · intro v tail e
            cases e
            rw [label]
            exact ⟨rfl,fun bad => by rw [bad] at label;contradiction,
              fun bad => by rw [bad] at label;contradiction⟩

theorem Payload.template (p : Licensed c .TemplateLiteral env ts rest xs) :
    Payload ts .template := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.token .NoSubstitutionTemplate []],[.call .SubstitutionTemplate Holes.args]] at m
  rw [←p.span]
  rcases List.mem_cons.mp m with rfl|m
  · cases h with
    | token tail =>
      cases tail
      cases (p.children rfl).head with
      | token cat parsed => exact lexeme parsed cat rfl (by decide) rfl rfl
  · cases List.mem_singleton.mp m
    cases h with
    | call _ lic more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact substitution lic



def payloadSlots : Form → List Atom
  | .name => [.token .IdentifierName []]
  | .privateName => [.token .PrivateIdentifier []]
  | .index => indexSlots
  | .template => [.call .TemplateLiteral [.pass .Yield,.pass .Await,.on .Tagged]]
  | .arguments => [.call .Arguments Holes.args]

def payloadWidths (form : Form) (n : Nat) :=
  if form = .index then [1,n-2,1] else [n]

private theorem aField (p : Fits c env (payloadSlots f) xs) (h : Supplied c xs rest) :
    Payload (xs.flatMap Node.span) f ∧
      xs.map width = payloadWidths f (xs.flatMap Node.span).length := by
  cases f with
  | name =>
    cases p with
    | token tail =>
      cases tail
      cases h.head with
      | token _ parsed => exact ⟨Payload.identifier parsed,rfl⟩
  | privateName =>
    cases p with
    | token tail =>
      cases tail
      cases h.head with
      | token _ parsed => exact ⟨Payload.privateField parsed,rfl⟩
  | arguments =>
    cases p with
    | call _ lic tail =>
      cases tail
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      exact ⟨Payload.arguments lic,rfl⟩
  | template =>
    cases p with
    | call _ lic tail =>
      cases tail
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      exact ⟨Payload.template lic,rfl⟩
  | index =>
    refine ⟨Payload.index p,?_⟩
    obtain ⟨t,_,rfl,_,h⟩ := Holes.stripWord p
    cases h with
    | call _ _ more =>
      obtain ⟨_,_,rfl,_,tail⟩ := Holes.stripWord more
      cases tail
      simp [width,Node.span,payloadWidths]

def segment (opt : Bool) (f : Form) :=
  if opt then Atom.word optional :: payloadSlots f
  else if f.property then Atom.word dot :: payloadSlots f else payloadSlots f

def Step.sizes (s : Step) :=
  if s.starts || s.form.property then 1 :: payloadWidths s.form (s.width-1)
  else payloadWidths s.form s.width

def Step.symbols (s : Step) := segment s.starts s.form

theorem decode (p : Fits c env (segment opt f) xs) (h : Supplied c xs rest) :
    ∃ s, s.starts = opt ∧ s.form = f ∧ Trailer (xs.flatMap Node.span) s ∧
      xs.map width = s.sizes := by
  let s : Step := ⟨f,opt,(xs.flatMap Node.span).length⟩
  refine ⟨s,rfl,rfl,⟨rfl,?_⟩,?_⟩
  · unfold segment at p
    unfold Mark
    dsimp only [s]
    split at p <;> rename_i e
    · obtain ⟨t,_,rfl,k,next⟩ := Holes.stripWord p
      simp only [ite_eq_left e]
      exact ⟨[t],_,rfl,⟨t,rfl,k⟩,(aField next h.tail).1⟩
    simp only [ite_eq_right e]
    split at p <;> rename_i e'
    · obtain ⟨t,_,rfl,k,next⟩ := Holes.stripWord p
      simp only [ite_eq_left e']
      exact ⟨[t],_,rfl,⟨t,rfl,k⟩,(aField next h.tail).1⟩
    · simp only [ite_eq_right e']
      exact ⟨[],_,rfl,rfl,(aField p h).1⟩
  · unfold segment at p
    dsimp only [s,Step.sizes]
    split at p <;> rename_i e
    · obtain ⟨t,_,rfl,_,next⟩ := Holes.stripWord p
      simp [e,width,Node.span,(aField next h.tail).2]
    split at p <;> rename_i e'
    · obtain ⟨t,_,rfl,_,next⟩ := Holes.stripWord p
      simp [e,e',width,Node.span,(aField next h.tail).2]
    · simpa [e,e'] using (aField p h).2

end Ecma262.Runtime.SourceAgreement.Localization.Chains
