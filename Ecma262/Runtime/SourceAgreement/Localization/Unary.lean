module

public import Ecma262.Runtime.SourceAgreement.Localization.Update

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Prefixes
open Grammar Layouts Residual SourceRejection SourceCode

private def cover := [Atom.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead [.pass .Yield]]
private def update := [Atom.call .UpdateExpression Holes.args]
private def branch (w : List Nat) := [Atom.word w,.call .UnaryExpression Holes.args]
private def all := update :: (unaryWords.map branch ++ [cover])

private theorem enabled
    (p : Licensed c .UnaryExpression env ts rest
      [.production .CoverAwaitExpressionAndAwaitUsingDeclarationHead part e sub]) :
    env .Await = true := by
  obtain ⟨r,m,ok,_,d,f⟩ := p
  have source : productions c .UnaryExpression =
      (⟨[],update,.always⟩ :: (unaryWords.map (fun w => ⟨[],branch w,.always⟩)) ++
        [⟨[(.Await,true)],cover,.always⟩]) := rfl
  rw [source] at m
  rcases List.mem_append.mp m with prior|end'
  · generalize ts ++ rest = both at d
    rcases List.mem_cons.mp prior with rfl|mem
    · cases d with
      | call => simp [Derivation.forest] at f
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      cases d with
      | word => simp [Derivation.forest] at f
  · cases List.mem_singleton.mp end'
    exact ok _ _ (.head _)

private theorem awaitStart
    (p : Licensed c .CoverAwaitExpressionAndAwaitUsingDeclarationHead env ts rest xs) :
    ∃ tail, text ts = waiting :: tail := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word waiting,.call .UnaryExpression [.pass .Yield,.on .Await]]] at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,k,_⟩ := Holes.stripWord h
  rw [←p.span]
  simp [text,Node.span,k]

private def unaryRow (active : Bool) (ts : Stream) :=
  let front := (text ts).head?.getD []
  if (operators active).contains front then
    if front = waiting then cover else branch front
  else update

private theorem uniqueRow (p : Licensed c .UnaryExpression env ts rest xs)
    (h : Fits c env slots xs) (m : slots ∈ all) :
    slots = unaryRow (env .Await) ts := by
  rw [←p.span]
  rcases List.mem_cons.mp m with rfl|m
  · unfold update at h
    cases h with
    | call _ lic more =>
      cases more
      obtain ⟨w,t,start,no⟩ := updateStart lic
      change w ∉ operators (env .Await) at no
      simp [unaryRow,Node.span,start,no,update]
  rcases List.mem_append.mp m with mem|last
  · obtain ⟨w,op,rfl⟩ := List.mem_map.mp mem
    unfold branch at h
    obtain ⟨t,_,rfl,word,_⟩ := Holes.stripWord h
    have active : w ∈ operators (env .Await) := List.mem_append_left _ op
    have ne : w ≠ waiting := by
      intro eq
      rw [eq] at op
      exact (by decide : waiting ∉ unaryWords) op
    simp [unaryRow,Node.span,text,word,active,ne,branch]
  · cases List.mem_singleton.mp last
    unfold cover at h
    cases h with
    | call _ lic more =>
      cases more
      obtain ⟨_,start⟩ := awaitStart lic
      have includeAwait : waiting ∈ operators true := by decide
      simp [unaryRow,Node.span,start,enabled p,includeAwait,cover]


theorem unaryExpression (c : Config) (n m d : Nat) : Safe c n m d .UnaryExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  change _ ∈ all at l r
  have same := (uniqueRow p a l).trans (uniqueRow q b r).symm
  cases same
  have widths : all.all (Enclosure.determined c 0) = true := rfl
  exact bad.elim (fun h => h.1 rfl)
    (fun h => h.2.2 (Enclosure.widths a b (List.all_eq_true.mp widths _ l) (p.span.trans q.span.symm)))


def selected : NT → Bool
  | .UpdateExpression | .UnaryExpression => true
  | _ => false

theorem selectedSound (yes : selected nt = true) : Safe c n m d nt := by
  unfold selected at yes
  split at yes
  · exact updateExpression _ _ _ _
  · exact unaryExpression _ _ _ _
  · contradiction

def active (c : Config) (n m d : Nat) :=
  (Sections.active c n m d).filter fun nt => !selected nt

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (active (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Sections.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d => (bad n m d).refine _ fun _ yes => selectedSound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Prefixes
