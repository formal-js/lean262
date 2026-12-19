module

public import Ecma262.Runtime.SourceAgreement.Localization.Markers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Residual
open Grammar Layouts

private def expression (args : List Argument) : List Atom := [.call .ExpressionBody args]
private def block (nt : NT) (args : List Argument) : List Atom :=
  [.word [123],.call nt args,.word [125]]

private def alternatives (args : List Argument) (nt : NT) (params : List Argument) : List Rule :=
  [⟨[],.look false [[.word [[123]]]] :: expression args,.always⟩,
   ⟨[],block nt params,.always⟩]

private theorem leftBrace (p : Fits c env (block nt args) xs) :
    ∃ t tail, xs.flatMap Node.span = t :: tail ∧ t.text.map Fin.val = [123] := by
  unfold block at p
  generalize e : [123] = op at p
  cases p with
  | word t _ => exact ⟨_,_,rfl,rfl⟩

private theorem guarded (forms : productions c nt = alternatives args kind params)
    (p : Licensed c nt env ts rest xs) (line : Fits c env (expression args) xs)
    (openBrace : ∃ t tail, ts = t :: tail ∧ t.text.map Fin.val = [123]) : False := by
  obtain ⟨r,m,_,_,d,rfl⟩ := p
  rw [forms,alternatives] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨t,_,rfl,word⟩ := openBrace
    cases d with
    | look guard _ =>
      simp [ahead,word] at guard
  · have tags := line.tags
    generalize e : ts ++ rest = toks at d
    cases d with
    | word _ next =>
      simp only [Derivation.forest,List.map_cons,tag,expression,symbol] at tags
      contradiction

theorem concise (forms : productions c nt = alternatives args kind params) : Safe c n m d nt := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,x,l,y,r,a,b,bad⟩ := bad
  have choices : rows c nt = [expression args,block kind params] := by rw [rows,forms];rfl
  rw [choices] at l r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l r
  have eq := p.span.trans q.span.symm
  rcases l with rfl|rfl <;> rcases r with rfl|rfl
  · rcases bad with ⟨ne,_⟩ | ⟨_,_,diff⟩
    · exact ne rfl
    · exact diff (equalWidths a b (by simp [anchored,expression,fixed]) eq)
  · exact guarded forms p a (q.span ▸ leftBrace b)
  · exact guarded forms q b (p.span ▸ leftBrace a)
  · rcases bad with ⟨ne,_⟩ | ⟨_,_,diff⟩
    · exact ne rfl
    · exact diff (equalWidths a b (by simp [anchored,block,fixed,variablePart]) eq)

theorem ordinaryArrowBody (c : Config) (n m d : Nat) : Safe c n m d .ConciseBody :=
  concise (args := [.pass .In,.off .Await]) (kind := .FunctionBody)
    (params := [.off .Yield,.off .Await]) rfl

theorem asyncArrowBody (c : Config) (n m d : Nat) : Safe c n m d .AsyncConciseBody :=
  concise (args := [.pass .In,.on .Await]) (kind := .AsyncFunctionBody)
    (params := []) rfl


private def functionWord := [102,117,110,99,116,105,111,110]

private def Begins (ts : Stream) (word : List Nat) :=
  ∃ t tail, ts = t :: tail ∧ t.text.map Fin.val = word

private theorem functionBegins (p : Licensed c .FunctionDeclaration env ts rest xs) :
    Begins ts functionWord := by
  obtain ⟨_,m,h⟩ := layout rfl p
  have yes : (rows c .FunctionDeclaration).all
      (fun row => (front row).head? == some functionWord) = true := by rfl
  have eq := beq_iff_eq.mp (List.all_eq_true.mp yes _ m)
  rw [←p.span]
  cases h with
  | word t more => exact ⟨_,_,rfl,Option.some.inj eq⟩
  | done | call | token => contradiction

private theorem notExpression (p : Licensed c .ExpressionStatement env ts rest xs)
    (start : Begins ts functionWord) : False := by
  obtain ⟨t,_,rfl,word⟩ := start
  obtain ⟨r,m,_,_,d,rfl⟩ := p
  change r ∈ rulesExpressionStatement at m
  cases List.mem_singleton.mp m
  cases d with
  | look guard _ =>
    simp [ahead,word,functionWord] at guard

private def skipStatement : List Atom → Bool
  | .call .ExpressionStatement _ :: _ => true
  | _ => false

private def blocked (c : Config) (row : List Atom) :=
  skipStatement row || (Categories.frontier c 3 row).all fun words =>
    match words with
    | [] => false
    | start :: _ => start != Categories.kind functionWord

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
private theorem blockedAll (c : Config) :
    (rows c .Statement).all (blocked c) = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem statement (p : Licensed c .Statement env ts rest xs)
    (start : Begins ts functionWord) : False := by
  obtain ⟨row,m,h⟩ := layout rfl p
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (blockedAll c) _ m) with yes|no
  · unfold skipStatement at yes
    split at yes
    · cases h with
      | call _ e more =>
        have empty : ∀ row ∈ rows c .Statement, row.length = 1 := by
          intro row mem
          exact of_decide_eq_true (List.all_eq_true.mp
            (show (rows c .Statement).all (fun row => decide (row.length = 1)) = true from rfl) _ mem)
        have one := empty _ m
        simp at one
        subst_vars
        cases more
        rw [←p.span,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at start
        exact notExpression e start
    · contradiction
  · obtain ⟨t,tail,e,k⟩ := start
    obtain ⟨ks,m,path⟩ := Categories.path h (p.children rfl) 3
    rw [p.span,e] at path
    have checked := List.all_eq_true.mp no _ m
    cases ks with
    | nil => contradiction
    | cons u vs =>
      have same : u = Categories.kind (t.text.map Fin.val) := (List.cons_prefix_cons.mp path).1
      rw [k] at same
      subst u
      simp at checked


private theorem fromCall (p : Fits c env [.call name args] xs) :
    ∃ rest ys, Licensed c name (bindArgs c env args) (xs.flatMap Node.span) rest ys := by
  cases p with
  | call _ h next =>
    cases next
    simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
    exact ⟨_,_,h⟩

private theorem different (a : Fits c env [.call .Statement args] xs)
    (b : Fits c env [.call .FunctionDeclaration params] ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : False := by
  obtain ⟨_,_,p⟩ := fromCall a
  obtain ⟨_,_,q⟩ := fromCall b
  exact statement p (eq.symm ▸ functionBegins q)

theorem labelled (c : Config) (n m d : Nat) : Safe c n m d .LabelledItem := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,x,l,y,r,a,b,bad⟩ := bad
  have options : rows c .LabelledItem =
      [[.call .Statement [.pass .Yield,.pass .Await,.pass .Return]],
       [.call .FunctionDeclaration [.pass .Yield,.pass .Await,.off .Default]]] := rfl
  rw [options] at l r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l r
  have eq := p.span.trans q.span.symm
  rcases l with rfl|rfl <;> rcases r with rfl|rfl
  · rcases bad with ⟨ne,_⟩|⟨_,_,ne⟩
    · exact ne rfl
    · exact ne (equalWidths a b rfl eq)
  · exact different a b eq
  · exact different b a eq.symm
  · rcases bad with ⟨ne,_⟩|⟨_,_,ne⟩
    · exact ne rfl
    · exact ne (equalWidths a b rfl eq)

def contextual : NT → Bool
  | .ConciseBody | .AsyncConciseBody | .LabelledItem => true
  | _ => false

theorem contextualSound (yes : contextual nt = true) : Safe c n m d nt := by
  unfold contextual at yes
  split at yes
  · exact ordinaryArrowBody _ _ _ _
  · exact asyncArrowBody _ _ _ _
  · exact labelled _ _ _ _
  · contradiction

def filtered (c : Config) (n m d : Nat) :=
  (sites c n m d).filter fun nt => !contextual nt

open SourceCode SourceRejection

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (filtered (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Enclosure.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d =>
    (remaining (bad n m d)).refine _ fun _ yes => contextualSound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Residual
