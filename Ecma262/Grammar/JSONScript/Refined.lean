module

public import Ecma262.Grammar.JSONScript.Steps
public import Ecma262.Grammar.JSONScript.Wrapper

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.JSONScript
open ASI Runtime.JSON

theorem all_written (ts : Stream) (n : Nat) :
    written (List.replicate n false) ts = ts := by
  induction ts generalizing n with
  | nil => cases n <;> rfl
  | cons t ts ih =>
    cases n with
    | zero => rfl
    | succ n => rw [List.replicate_succ,written,ih]

private theorem restore_written_fold (xs : List Node) (n : Nat) (rev : List Node)
    (ih : ∀ x ∈ xs, ∀ len, restoreSpans (List.replicate len false) x = x) :
    ((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (List.replicate n false,rev)).2.reverse = rev.reverse ++ xs := by
  induction xs generalizing n rev with
  | nil => simp
  | cons x xs rest =>
    simp only [List.forall_mem_cons] at ih
    simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons,List.drop_replicate,ih.1]
    rw [rest _ _ ih.2]
    simp

/-- When ASI inserts nothing, restoring original source spans leaves
the entire tree identical, including all lexical subtrees. -/
theorem restore_written (tree : Node) (n : Nat) :
    restoreSpans (List.replicate n false) tree = tree := by
  induction tree using Supplemental.childrenInduction generalizing n with
  | step node ih =>
    cases node with
    | terminal | token => rfl
    | production nt ts env children =>
      unfold restoreSpans
      rw [Node.fold,Supplemental.fold_children]
      exact (congrArg (Node.production nt (written (List.replicate n false) ts) env)
        (restore_written_fold children n [] ih)).trans (by rw [all_written];rfl)

theorem refined_text
    (lexed : Lexed c .Script [] [] true [] gs src tokens (List.replicate tokens.length false))
    {parse : Parse c .Script [] tokens}
    (steps : Steps c .Script [] [] tokens tokens (List.replicate tokens.length false)
      (roles .other parse))
    (refined : FullyRefines c (root parse) new) :
    RefinedText c .Script [] src new := by
  have result : RefinedText c .Script [] src
      (restoreSpans (List.replicate tokens.length false) new) :=
    .parsed lexed parse steps refined
  rwa [restore_written] at result

/-- ParseJSON, lexical and syntactic obligations. The recognizer, the generated
lexical and syntactic grammar, ASI, and all supplemental parses agree
on the same concrete witness. Both the original cover and the fully
refined tree project to the very same JSON tree. -/
theorem refined_document (doc : Parser.document choice s = some tree) :
    ∃ (w : Script.Witness s) (refined : Node),
      Contextual w ∧ FullyRefines {} (root w.derivation) refined ∧
      RefinedText {} .Script [] (Script.wrapped s) refined ∧
      Script.project choice (root w.derivation) = some tree ∧
      Script.project choice refined = some tree := by
  obtain ⟨ts,scan,expr⟩ := (JSONText.document_tree _ _ _).mp doc
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,lexed,raw,steps⟩ :=
    tokenize_steps (s := s) scan
  obtain ⟨b,correct,done⟩ := Projection.correct_complete expr align (Projection.valid_scan scan)
  obtain ⟨p,new,ref,oldProject,newProject⟩ :=
    Projection.wrap_refined left right last correct.2 (Complete.refined done)
  exact ⟨⟨{},rfl,gs,_,lexed.scan,p⟩,new,⟨rfl,lexed,steps p,raw⟩,ref,
    refined_text lexed (steps p) ref,oldProject,newProject⟩

theorem refined_agreement (r : Runtime.Realm) (s : JSString)
    (text : JSONText.Text (UTF16.stringToCodePoints s)) :
    ∃ (w : Script.Witness s) (refined : Node) (tree : Tree),
      Contextual w ∧ FullyRefines {} (root w.derivation) refined ∧
      RefinedText {} .Script [] (Script.wrapped s) refined ∧
      Parser.document r.options.roundUp s = some tree ∧
      Script.project r.options.roundUp (root w.derivation) = some tree ∧
      Script.project r.options.roundUp refined = some tree ∧
      Script.checked r s w = parseJSON r s := by
  obtain ⟨tree,doc⟩ := (JSONText.exact r.options.roundUp s).mpr text
  obtain ⟨w,refined,ctx,full,parsed,project,final⟩ := refined_document doc
  exact ⟨w,refined,tree,ctx,full,parsed,doc,project,final,Script.agree r s w tree project doc⟩

end Ecma262.Grammar.JSONScript
