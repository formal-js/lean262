module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Guard

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Overlap
open Grammar Layouts Chains ForSites

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Keep the entire cover span. At this stage the pinned grammar
admits await followed by a UnaryExpression, even when that span will
fail the subsequent AwaitUsingDeclarationHead refinement. -/
inductive StartOf (w : Bool) : Stream → Prop
  | constant (word : spellingOf t = constWord) : StartOf w (t :: more)
  | binding (keyword : near (spellingOf t))
      (next : follows (Operators.identify (spellingOf u))) : StartOf w (t :: u :: more)
  | bracket (keyword : spellingOf t = letWord) (next : spellingOf u = [91]) :
      StartOf w (t :: u :: more)
  | awaited (on : w = true) (beginning : ∃ u us, pre = u :: us ∧ spellingOf u = awaitWord)
      (endOfCover : Complete true pre) (name : Name t) : StartOf w (pre ++ t :: more)

theorem keyword (p : Licensed c .LetOrConst env ts rest xs) :
    ∃ t, ts = [t] ∧ (spellingOf t = letWord ∨ spellingOf t = constWord) := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word letWord],[.word constWord]] at m
  rw [←p.span]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;>
    obtain ⟨t,_,rfl,e,last⟩ := Holes.stripWord h <;> cases last
  · exact ⟨t,rfl,.inl e⟩
  · exact ⟨t,rfl,.inr e⟩

private theorem ordinary (p : Licensed c .LetOrConst env ts rest xs)
    (q : Licensed c .BindingList env' us suffix ys) (w : Bool) (tail : Stream) :
    StartOf w (ts ++ (us ++ tail)) := by
  obtain ⟨t,rfl,word⟩ := keyword p
  rcases word with word|word
  · obtain ⟨u,_,rfl,head⟩ := listStart q
    have key : near (spellingOf t) := by rw [word];rfl
    rcases head with h|⟨_,h|h⟩
    · exact .binding key (Bool.or_eq_true_iff.mpr (.inl h))
    · exact .bracket word h
    · exact .binding key (by rw [h];rfl)
  exact .constant word

private theorem usingStart (p : Licensed c .UsingDeclaration env ts rest xs) (w : Bool) :
    StartOf w ts := by
  obtain ⟨_,mem,head⟩ := layout rfl p
  change _ ∈ [[Atom.word usingWord,.call .BindingList
    [.pass .In,.pass .Yield,.pass .Await,.off .Pattern],.word [59]]] at mem
  cases List.mem_singleton.mp mem
  rw [←p.span]
  obtain ⟨t,_,rfl,word,head⟩ := Holes.stripWord head
  cases head with
  | call _ bind _ =>
    obtain ⟨u,_,rfl,d⟩ := listStart bind
    have name : Name u := d.resolve_right (by rintro ⟨on,_⟩;contradiction)
    exact .binding (t := t) (by rw [spellingOf,word];rfl) (Bool.or_eq_true_iff.mpr (.inl name))

private theorem coverStart (p : Licensed c headGoal env ts rest xs) :
    ∃ t more, ts = t :: more ∧ spellingOf t = awaitWord := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word awaitWord,.call .UnaryExpression [.pass .Yield,.on .Await]]] at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,k,_⟩ := Holes.stripWord h
  rw [←p.span]
  exact ⟨_,_,rfl,k⟩

private theorem awaitStart (p : Licensed c .AwaitUsingDeclaration env ts rest xs) :
    StartOf true ts := by
  obtain ⟨_,m,f⟩ := layout rfl p
  change _ ∈ [awaitRow] at m
  cases List.mem_singleton.mp m
  rw [←p.span]
  unfold awaitRow at f
  cases f with
  | call _ a tail =>
    cases tail with
    | call _ b _ =>
      obtain ⟨_,_,rfl,h⟩ := listStart b
      exact .awaited rfl (coverStart a) (cover a) (h.resolve_right (by rintro ⟨w,_⟩;contradiction))

theorem lexical (p : Licensed c .LexicalDeclaration env ts rest xs) : StartOf (env .Await) ts := by
  have span := p.span
  obtain ⟨r,m,en,_,d,e⟩ := p
  obtain ⟨row,form,h⟩ := fits d (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule rfl m)).1
  rw [e] at h
  rw [←span]
  change _ ∈ rulesLexicalDeclaration at m
  simp only [rulesLexicalDeclaration,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> cases List.mem_singleton.mp form
  · cases h with
    | call _ key more => cases more with
      | call _ names _ => exact ordinary key names _ _
  · cases h with
    | call _ use more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact usingStart use _
  · cases h with
    | call _ use more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      rw [en .Await true (.head _)]
      exact awaitStart use

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Overlap
