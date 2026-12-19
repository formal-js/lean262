module

public import Ecma262.Runtime.ImportAudit.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar ModuleNames
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure RawAttribute where
  key : Branch
  value : Token
  lexical : List Node

def decode (a : RawAttribute) : ModuleResult ImportAttribute := do
  return ⟨← attributeKey (a.key.node .AttributeKey),← string (.token .StringLiteral a.value a.lexical)⟩

inductive RawList : Branch → List RawAttribute → Prop where
  | last : RawList ⟨ts,ρ,[k.node .AttributeKey,.terminal colon,.token .StringLiteral t lex]⟩ [⟨k,t,lex⟩]
  | more (tail : RawList next xs) :
    RawList ⟨ts,ρ,[k.node .AttributeKey,.terminal colon,.token .StringLiteral t lex,
      .terminal c,next.node .WithEntries]⟩ (⟨k,t,lex⟩::xs)

inductive With : Branch → List RawAttribute → Prop where
  | empty : With ⟨ts,ρ,[.terminal w,.terminal l,.terminal u]⟩ []
  | entries (raw : RawList next xs) :
    With ⟨ts,ρ,[.terminal w,.terminal l,next.node .WithEntries,.terminal u]⟩ xs
  | trailing (raw : RawList next xs) :
    With ⟨ts,ρ,[.terminal w,.terminal l,next.node .WithEntries,.terminal c,.terminal u]⟩ xs

theorem RawList.decoded (list : RawList b xs) :
    withClauseToAttributes (b.node .WithEntries) = xs.mapM decode := by
  induction list with
  | last => simp only [List.mapM_cons,List.mapM_nil,decode,bind_assoc,pure_bind]; rfl
  | more _ ih =>
    rw [List.mapM_cons,← ih]
    simp only [decode,bind_assoc,pure_bind]; rfl

theorem With.decoded (attrs : With b xs) :
    withClauseToAttributes (b.node .WithClause) =
      (do return sortAttributes (← xs.mapM decode)) := by
  cases attrs with
  | empty => simp only [List.mapM_nil,pure_bind,sortAttributes,List.mergeSort_nil]; rfl
  | entries raw | trailing raw => rw [← raw.decoded]; rfl

private theorem generatedList (rule : r ∈ productions cfg .WithEntries)
    (d : Derivation cfg (productions cfg) ρ atoms src rest) (eq : atoms = r.rhs) (span : Stream) (n : Nat) (bound : sizeOf d < n) :
    ∃ xs, RawList ⟨span,ρ,d.forest⟩ xs := by
  induction n generalizing ρ r atoms src rest span with
  | zero => omega
  | succ n ih =>
    change r ∈ rulesWithEntries at rule
    simp only [rulesWithEntries,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl <;> cases eq
    · cases d with
      | call _ _ _ _ more =>
        cases more with
        | word _ next =>
          cases next with
          | token _ done =>
            cases done
            exact ⟨_,.last (k := ⟨_,_,_⟩)⟩
    · cases d with
      | call _ _ _ _ more =>
        cases more with
        | word _ next =>
          cases next with
          | token _ comma =>
            cases comma with
            | word _ tail =>
              cases tail with
              | call sub _ child _ done =>
                cases done
                obtain ⟨_,rest⟩ := ih sub child rfl _ (by simp at bound; omega)
                exact ⟨_,.more (k := ⟨_,_,_⟩) rest⟩

theorem generatedWith (rule : r ∈ productions cfg .WithClause)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (span : Stream) :
    ∃ xs, With ⟨span,ρ,d.forest⟩ xs := by
  change r ∈ rulesWithClause at rule
  simp only [rulesWithClause,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases d with
    | word _ more =>
      cases more with
      | word _ last =>
        cases last with
        | word _ done =>
          cases done
          exact ⟨_,.empty⟩
  · cases d with
    | word _ more =>
      cases more with
      | word _ next =>
        cases next with
        | call sub _ child _ tail =>
          obtain ⟨_,list⟩ := generatedList sub child rfl _ _ (Nat.lt_succ_self _)
          cases tail with
          | skip last =>
            cases last with
            | word _ done =>
              cases done
              exact ⟨_,.entries list⟩
          | take comma =>
            cases comma with
            | word _ last =>
              cases last with
              | word _ done =>
                cases done
                exact ⟨_,.trailing list⟩

end Ecma262.Runtime.ImportAudit
