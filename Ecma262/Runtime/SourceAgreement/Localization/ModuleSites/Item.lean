module

public import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Starts

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ModuleSites
open Grammar Layouts Categories Residual

private def beginsWith (word : List Nat) : List Atom → Bool
  | .word w :: _ => w == word
  | _ => false

private theorem heading (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (check : (rows c nt).all (beginsWith w)) :
    ∃ t tail, ts = t :: tail ∧ t.text.map Fin.val = w := by
  obtain ⟨_,m,h⟩ := layout syn p
  have ok := List.all_eq_true.mp check _ m
  rw [←p.span]
  cases h with
  | word t more => exact ⟨t,_,rfl,beq_iff_eq.mp ok⟩
  | _ => contradiction

theorem exportStart (p : Licensed c .ExportDeclaration env ts rest xs) :
    ∃ t tail, ts = t :: tail ∧ t.text.map Fin.val = exportWord :=
  heading p rfl rfl

private def staticStart : List Categories.Kind → Bool
  | _ :: k :: _ => decide (k ≠ kind [40] ∧ k ≠ kind [46])
  | _ => false

/-- Following the four nested calls for a default binding reaches
Identifier. Thus an import call and import.meta are both excluded. -/
private theorem imports (c : Config) :
    (rows c .ImportDeclaration).all (fun row => (frontier c 4 row).all staticStart) := by rfl

theorem importStart (p : Licensed c .ImportDeclaration env ts rest xs) :
    ∃ t u tail, ts = t :: u :: tail ∧ t.text.map Fin.val = importWord ∧
      u.text.map Fin.val ≠ [40] ∧ u.text.map Fin.val ≠ [46] := by
  obtain ⟨t,more,rfl,first⟩ := heading p rfl (w := importWord) rfl
  obtain ⟨_,m,h⟩ := layout rfl p
  obtain ⟨ks,v,pre⟩ := path h (p.children rfl) 4
  have yes := List.all_eq_true.mp (List.all_eq_true.mp (imports c) _ m) _ v
  rw [p.span] at pre
  match ks with
  | _ :: k :: _ =>
    obtain ⟨a,b⟩ := of_decide_eq_true yes
    cases more with
    | nil => simp [kinds] at pre
    | cons u tail =>
      have eq : k = kind (u.text.map Fin.val) :=
        (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp pre).2).1
      exact ⟨t,u,tail,rfl,first,fun e => a (eq.trans (congrArg kind e)),
        fun e => b (eq.trans (congrArg kind e))⟩
  | [] | [_] => contradiction

private def importsRow := [Atom.call .ImportDeclaration []]
private def exportsRow := [Atom.call .ExportDeclaration []]
private def statementsRow := [Atom.call .StatementListItem [.off .Yield,.on .Await,.off .Return]]

def itemRow : Stream → List Atom
  | [] => statementsRow
  | t :: more =>
    if t.text.map Fin.val = exportWord then exportsRow
    else if t.text.map Fin.val = importWord then
      match more with
      | u :: _ => if u.text.map Fin.val = [40] ∨ u.text.map Fin.val = [46] then statementsRow else importsRow
      | [] => statementsRow
    else statementsRow

theorem importRow (p : Licensed c .ImportDeclaration env ts rest xs) (s : Stream) :
    itemRow (ts ++ s) = importsRow := by
  obtain ⟨t,u,tail,rfl,first,l,r⟩ := importStart p
  have ne : importWord ≠ exportWord := by decide
  simp [itemRow,first,ne,l,r]

theorem exportRow (p : Licensed c .ExportDeclaration env ts rest xs) (s : Stream) :
    itemRow (ts ++ s) = exportsRow := by
  obtain ⟨t,tail,rfl,first⟩ := exportStart p
  simp [itemRow,first]

theorem statementRow (p : Licensed c .StatementListItem env ts rest xs) (s : Stream) :
    itemRow (ts ++ s) = statementsRow := by
  obtain ⟨t,more,eq,ne,k⟩ := (statementStart p).append s
  simp only [eq,itemRow,ne,↓reduceIte]
  split
  · rename_i word
    obtain ⟨u,tail,rfl,tag⟩ := k word
    exact ite_eq_left tag
  · rfl

private theorem decode (a : Fits c env x xs) (l : x ∈ rows c .ModuleItem) :
    x = itemRow (xs.flatMap Node.span) := by
  change x ∈ [importsRow,exportsRow,statementsRow] at l
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl
  · unfold importsRow at a
    cases a with
    | call _ p more => cases more; exact (importRow p []).symm
  · unfold exportsRow at a
    cases a with
    | call _ p more => cases more; exact (exportRow p []).symm
  · unfold statementsRow at a
    cases a with
    | call _ p more => cases more; exact (statementRow p []).symm

theorem moduleItem (c : Config) : Safe c 2 2 2 .ModuleItem := by
  rintro w ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩
  rcases bad with ⟨ne,_⟩|⟨_,no,_⟩
  · exact ne ((decode a l).trans (by rw [p.span,←q.span,←decode b r]))
  · have det := List.all_eq_true.mp
      (show (rows c .ModuleItem).all (Enclosure.determined c 2) = true from rfl) _ l
    rw [det] at no; contradiction

end Ecma262.Runtime.SourceAgreement.Localization.ModuleSites
