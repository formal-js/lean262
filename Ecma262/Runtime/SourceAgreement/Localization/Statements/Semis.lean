module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Lists

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements
open Grammar Layouts Nesting

/-- The first semicolon at the starting delimiter depth ends this
statement. Semicolons inside any nested syntax are irrelevant. -/
def Semi (ts : Stream) := ∃ pre semi, ts = pre ++ [semi] ∧ Marker false 0 pre semi []

namespace Semi

theorem unique (p : Semi ts) (q : Semi us) (eq : ts ++ rest = us ++ suffix) : ts = us := by
  obtain ⟨pre,t,rfl,h⟩ := p
  obtain ⟨head,u,rfl,k⟩ := q
  rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append] at eq
  have a : Marker false 0 pre t rest := ⟨h.before,h.change,h.level,h.side⟩
  have b : Marker false 0 head u suffix := ⟨k.before,k.change,k.level,k.side⟩
  obtain ⟨rfl,rfl,_⟩ := a.same b eq
  rfl

theorem last (p : Summary lo 0 pre) (hi : 0 < lo) (word : t.text.map Fin.val = [59]) :
    Semi (pre ++ [t]) := by
  have e : stamp t = (0,0) := by rw [stamp,word];rfl
  exact ⟨_,_,rfl,p.balance,by rw [e],by rw [e],p.hidden hi⟩

theorem single (p : Licensed c nt env pre rest xs) (syn : LexicalAudit.syntactic nt)
    (delta : Nesting.delta nt = 0) (hi : 0 < threshold nt) (word : t.text.map Fin.val = [59]) :
    Semi (pre ++ [t]) := by
  have good := summary p syn
  rw [delta] at good
  exact last good hi word

theorem through (f : Fits c env row xs) (ok : check l d row) (noTokens : row.all (fun a => match a with | .token .. => false | _ => true)) :
    Summary l d (xs.flatMap Node.span) := by
  induction f generalizing l d with
  | done =>
    cases beq_iff_eq.mp ok
    exact Summary.empty _
  | word t _ ih =>
    obtain ⟨low,next⟩ := Bool.and_eq_true_iff.mp ok
    exact (Summary.one t).append (ih next (Bool.and_eq_true_iff.mp noTokens).2) (of_decide_eq_true low)
  | token => contradiction
  | call syn lic _ ih =>
    obtain ⟨low,next⟩ := Bool.and_eq_true_iff.mp ok
    exact (summary lic syn).append (ih next (Bool.and_eq_true_iff.mp noTokens).2) (of_decide_eq_true low)

def ends (row : List Atom) :=
  match row.reverse with
  | .word [59] :: rest => check 1 0 rest.reverse && rest.reverse.all (fun a => match a with | .token .. => false | _ => true)
  | _ => false

theorem row (h : Fits c env slots xs) (ok : ends slots = true) : Semi (xs.flatMap Node.span) := by
  unfold ends at ok
  split at ok
  · rename_i pre eq
    have same := congrArg List.reverse eq
    simp only [List.reverse_reverse,List.reverse_cons] at same
    subst slots
    obtain ⟨_,t,rfl,e,f⟩ := Holes.stripLast h
    rw [List.flatMap_append,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
    exact last (through f (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2) (by decide) e
  · contradiction

theorem direct (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (good : (rows c nt).all ends) : Semi ts := by
  obtain ⟨_,m,h⟩ := layout syn p
  rw [←p.span]
  exact row h (List.all_eq_true.mp good _ m)

theorem variableStatement (p : Licensed c .VariableStatement env ts rest xs) : Semi ts :=
  direct p rfl rfl

theorem lexical (p : Licensed c .LexicalDeclaration env ts rest xs) : Semi ts := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.call .LetOrConst [],.call .BindingList
       [.pass .In,.pass .Yield,.pass .Await,.on .Pattern],.word [59]],
     [.call .UsingDeclaration [.pass .In,.pass .Yield,.pass .Await]],
     [.call .AwaitUsingDeclaration [.pass .In,.pass .Yield]]] at m
  rw [←p.span]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact row h rfl
  all_goals
    cases h with
    | call syn lic more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact direct lic syn rfl

end Semi
end Ecma262.Runtime.SourceAgreement.Localization.Statements
