module

public import Ecma262.Runtime.SourceAgreement.Localization.Try

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Sections
open Grammar Layouts Nesting Residual SourceRejection SourceCode

def withWord := [119,105,116,104]
private def importWord := [105,109,112,111,114,116]
def fromWord := [102,114,111,109]
private def first := Atom.word importWord
private def specifier := Atom.call .ModuleSpecifier []
private def fromClause := Atom.call .FromClause []
private def withClause := Atom.call .WithClause []
private def imports := Atom.call .ImportClause []
private def dataClause := [first,specifier]
private def fullClause := [first,imports,fromClause]
private def endings := [fullClause,fullClause ++ [withClause],dataClause,dataClause ++ [withClause]]

private theorem spec (p : Licensed c .ModuleSpecifier env ts rest xs) :
    ∃ t, ts = [t] ∧ Enclosure.Whole ts ∧ depth ts = 0 := by
  · obtain ⟨_,m,h⟩ := layout rfl p
    change _ ∈ [[Atom.token .StringLiteral []]] at m
    cases List.mem_singleton.mp m
    cases h with
    | token next =>
      cases next
      exact ⟨_,p.span.symm,Enclosure.intact p rfl (n := 0) rfl,(summary p rfl).balance⟩

theorem fromPart (p : Licensed c .FromClause env ts rest xs) :
    ∃ t u, ts = [t,u] ∧ t.text.map Fin.val = fromWord ∧
      Enclosure.Whole [u] ∧ depth [u] = 0 := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word fromWord,specifier]] at m
  cases List.mem_singleton.mp m
  obtain ⟨t,_,rfl,e,a⟩ := Holes.stripWord h
  unfold specifier at a
  cases a with
  | call _ lic more =>
    cases more
    obtain ⟨u,rfl,i,k⟩ := spec lic
    exact ⟨t,u,by rw [←p.span];rfl,e,i,k⟩

private def entries := Atom.call .WithEntries []
private def attrs : List (List Atom) := [
  [.word [123],.word [125]],
  [.word [123],entries,.word [125]],
  [.word [123],entries,.word [44],.word [125]]]

theorem withPart (p : Licensed c .WithClause env ts rest xs) :
    ∃ t body, ts = t :: body ∧ t.text.map Fin.val = withWord ∧
      Enclosure.Whole body ∧ depth body = 0 := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ attrs.map (Atom.word withWord :: ·) at m
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,ys,rfl,e,a⟩ := Holes.stripWord h
  have eq : ts = t :: ys.flatMap Node.span := p.span.symm
  have zero : depth ts = 0 := (summary p rfl).balance
  rw [eq,cons,stamp,e] at zero
  change 0 + depth (ys.flatMap Node.span) = 0 at zero
  exact ⟨_,_,eq,e,Enclosure.whole a
    (List.all_eq_true.mp (show attrs.all (Enclosure.isolated c 0) = true from rfl) _ mem),
    by simpa using zero⟩


private def lengthCode (size : Nat) (t : Token) (body : Stream) : List Atom × List Nat :=
  let tail := if t.text.map Fin.val = withWord then ([withClause],[body.length+1],body.length+1)
    else ([],[],0)
  if size = 2 + tail.2.2 then
    (dataClause ++ tail.1,[1,1] ++ tail.2.1)
  else (fullClause ++ tail.1,[1,size - tail.2.2 - 3,2] ++ tail.2.1)

private theorem lengths (p : Fits c env slots xs) (m : slots ∈ endings) :
    ∃ t body, EndPart (xs.flatMap Node.span) t body ∧
      (slots,xs.map width) = lengthCode (xs.flatMap Node.span).length t body := by
  simp only [endings,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · unfold fullClause first imports fromClause at p
    obtain ⟨a,_,rfl,_,h⟩ := Holes.stripWord p
    cases h with
    | @call _ _ pre _ _ _ _ _ _ r =>
      cases r with
      | call _ lic more =>
        cases more
        obtain ⟨t,u,rfl,e,i,k⟩ := fromPart lic
        have ne : fromWord ≠ withWord := by decide
        refine ⟨t,[u],⟨a :: pre,by simp [Node.span],i,k⟩,?_⟩
        simp [lengthCode,e,ne,fullClause,width,Node.span]
  · unfold fullClause first imports fromClause at p
    obtain ⟨a,_,rfl,_,h⟩ := Holes.stripWord p
    cases h with
    | @call _ _ pre _ _ _ _ _ _ r =>
      cases r with
      | call _ lic more =>
        obtain ⟨f,u,rfl,_,_,_⟩ := fromPart lic
        unfold withClause at more
        cases more with
        | call _ w end' =>
          cases end'
          obtain ⟨t,b,rfl,e,i,k⟩ := withPart w
          refine ⟨t,b,⟨a :: (pre ++ [f,u]),by simp [Node.span],i,k⟩,?_⟩
          simp [lengthCode,e,fullClause,width,Node.span]
          split
          · omega
          · simp only [Prod.mk.injEq,List.cons.injEq,true_and,and_true]
            omega
  · unfold dataClause first specifier at p
    obtain ⟨a,_,rfl,start,h⟩ := Holes.stripWord p
    cases h with
    | call _ lic more =>
      cases more
      obtain ⟨u,rfl,i,k⟩ := spec lic
      have ne : importWord ≠ withWord := by decide
      exact ⟨a,[u],⟨[],rfl,i,k⟩,by simp [lengthCode,start,ne,dataClause,width,Node.span]⟩
  · unfold dataClause first specifier at p
    obtain ⟨a,_,rfl,_,h⟩ := Holes.stripWord p
    cases h with
    | call _ lic more =>
      obtain ⟨u,rfl,_,_⟩ := spec lic
      unfold withClause at more
      cases more with
      | call _ w end' =>
        cases end'
        obtain ⟨t,b,rfl,e,i,k⟩ := withPart w
        exact ⟨t,b,⟨[a,u],by simp [Node.span],i,k⟩,by simp [lengthCode,e,dataClause,width,Node.span];omega⟩


theorem importDeclaration (c : Config) (n m d : Nat) : Safe c n m d .ImportDeclaration := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  have clauses : rows c .ImportDeclaration = endings.map (· ++ [.word [59]]) := rfl
  rw [clauses] at l r
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp l
  obtain ⟨_,v,rfl⟩ := List.mem_map.mp r
  obtain ⟨_,_,rfl,_,i⟩ := Holes.stripLast a
  obtain ⟨_,_,rfl,_,j⟩ := Holes.stripLast b
  have eq := p.span.trans q.span.symm
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at eq
  have same := (List.append_inj' eq rfl).1
  obtain ⟨_,_,ha,e⟩ := lengths i u
  obtain ⟨_,_,hb,f⟩ := lengths j v
  rw [same] at ha e
  obtain ⟨rfl,rfl⟩ := ha.same hb
  obtain ⟨rfl,sizes⟩ := Prod.mk.inj (e.trans f.symm)
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 (by
    rw [List.map_append,List.map_append,sizes];rfl))


def selected : NT → Bool
  | .DoWhileStatement | .TryStatement | .ImportDeclaration => true
  | _ => false

theorem selectedSound (yes : selected nt = true) : Safe c n m d nt := by
  unfold selected at yes
  split at yes
  · exact doWhile _ _ _ _
  · exact tryStatement _ _ _ _
  · exact importDeclaration _ _ _ _
  · contradiction

def active (c : Config) (n m d : Nat) :=
  (Paths.active c n m d).filter fun nt => !selected nt

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (active (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Paths.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d => (bad n m d).refine _ fun _ yes => selectedSound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Sections
