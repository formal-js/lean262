module

public import Ecma262.Grammar.LexicalDeterminism.Conflict

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit

def Possible (c : Config) (t : Token) (right : Stream) (env : Env) (parent : SemicolonRole)
    (body : List Atom) (before : Stream) :=
  ∃ role kind, Reaches c t right env parent body before role false kind

theorem Possible.enter (row : r ∈ productions c nt)
    (enabled : ∀ p b, (p,b) ∈ r.conditions → bindArgs c env args p = b)
    (check : acceptsPrefix c (bindArgs c env args) r before t right)
    (path : Possible c t right (bindArgs c env args) (childRole parent nt) r.rhs before) :
    Possible c t right env parent (.call nt args :: body) before := by
  obtain ⟨_,_,d⟩ := path
  exact ⟨_,_,.call row enabled check d⟩

theorem Possible.prior (d : Derives c env [a] (part ++ (before ++ t :: right))
    (before ++ t :: right)) (h : Possible c t right env parent body before) :
    Possible c t right env parent (a :: body) (part ++ before) := by
  obtain ⟨_,_,p⟩ := h
  exact ⟨_,_,.prior d p⟩

theorem Possible.word {w : Token} (text : w.text.map Fin.val = literal)
    (h : Possible c t right env parent body before) :
    Possible c t right env parent (.word literal :: body) (w :: before) :=
  Possible.prior (part := [w]) ⟨.word text .done⟩ h

theorem Possible.look (test : alts.any (fun seq => ahead seq (before ++ t :: right)) = b)
    (h : Possible c t right env parent body before) :
    Possible c t right env parent (.look b alts :: body) before :=
  Possible.prior (part := []) ⟨.look test .done⟩ h

private theorem ident (c : Config) (start : identifierCharAllowed true p = true)
    (ok : ∀ x ∈ tail, identifierCharAllowed false x = true) (rest : Source) :
    lexical c .IdentifierName ((p :: tail) ++ rest) rest := by
  obtain ⟨xs,rfl⟩ : ∃ xs : Source, tail = xs.reverse := ⟨tail.reverse,by simp⟩
  induction xs generalizing rest with
  | nil =>
    have h := identifier_start c rest start
    obtain ⟨d⟩ := h
    exact ⟨Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) d rfl .done⟩
  | cons x xs ih =>
    rw [List.reverse_cons] at ok ⊢
    have id := ih (x :: rest) (fun q mem => ok q (List.mem_append_left _ mem))
    have part := allowed_char c rest (ok x (by simp))
    have row : Derives c (fun _ => false) [.call .IdentifierPart []] (input (x :: rest)) (input rest) := by
      obtain ⟨d⟩ := part
      exact ⟨Derivation.call (part := input [x]) (ts := input rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) d rfl .done⟩
    have sub := (Chart.Body.cons_iff (c := c) (ρ := fun _ => false)
      (body := [.call .IdentifierPart []]) (.call .IdentifierName [])).mpr ⟨_,id,row⟩
    rw [show (p :: (xs.reverse ++ [x])) ++ rest = (p :: xs.reverse) ++ x :: rest by simp]
    unfold lexical
    rw [Notation.alternative_iff]
    refine ⟨⟨[],_,.always⟩,input (p :: xs.reverse ++ [x]),.tail _ (.head _),?_,rfl,sub,rfl⟩
    simp [input]

private theorem source_eq {xs ys : Source} (eq : xs.map Fin.val = ys.map Fin.val) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨e,h⟩ := List.cons.inj eq
      rw [Fin.ext e,ih h]

theorem Sensitive.identifier (site : Sensitive t u) (c : Config) :
    lexical c .IdentifierName t.text [] ∧ (Condition.exclude ReservedWord).holds c (spelling [t]) = true := by
  rcases site.2 with ⟨h,_⟩|⟨h|h,_⟩
  · have eq : t.text = [108,101,116] := source_eq h
    rw [eq]
    exact ⟨ident (tail := [101,116]) c rfl (by simp;decide) [],by simp [spelling,eq];rfl⟩
  · have eq : t.text = [97,115,121,110,99] := source_eq h
    rw [eq]
    exact ⟨ident (tail := [115,121,110,99]) c rfl (by simp;decide) [],by simp [spelling,eq];rfl⟩
  · have eq : t.text = [117,115,105,110,103] := source_eq h
    rw [eq]
    exact ⟨ident (tail := [115,105,110,103]) c rfl (by simp;decide) [],by simp [spelling,eq];rfl⟩

private theorem as_identifier (site : Sensitive t u) :
    Possible c t right env parent (.call .Identifier args :: body) [] := by
  obtain ⟨id,ok⟩ := site.identifier c
  have h : Derives c (bindArgs c env args) [.call .IdentifierName []] (input t.text) [] :=
    Notation.call_change (args := []) (ρ := fun _ => false) rfl id
  obtain ⟨lex⟩ := h
  apply Possible.enter (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp)
  · exact ⟨⟨.token lex .done⟩,ok⟩
  · exact ⟨_,_,.token ⟨lex⟩⟩

theorem statement_path (site : Sensitive t u) :
    Possible c t right env parent (.call .Statement args :: body) [] := by
  apply Possible.enter (r := ⟨[],[.call .LabelledStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩) _ (by simp) (by trivial)
  · apply Possible.enter (r := ⟨[],_,.always⟩) (.head _) (by simp) (by trivial)
    apply Possible.enter (r := ⟨[],_,.always⟩) (.head _) (by simp) (by trivial)
    exact as_identifier site
  · repeat' first | exact List.Mem.head _ | apply List.Mem.tail

private theorem lhs_path (site : Sensitive t u) :
    Possible c t right env parent (.call .LeftHandSideExpression args :: body) [] := by
  iterate 3 apply Possible.enter (r := ⟨[],_,.always⟩) (.head _) (by simp) (by trivial)
  apply Possible.enter (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (by trivial)
  apply Possible.enter (r := ⟨[],_,.always⟩) (.head _) (by simp) (by trivial)
  exact as_identifier site

private theorem expression (site : Sensitive t u) :
    Possible c t right env parent (.call .Expression args :: body) [] := by
  iterate 17 apply Possible.enter (r := ⟨[],_,.always⟩) (.head _) (by simp) (by trivial)
  exact lhs_path site

private theorem skip_let (notLet : t.text.map Fin.val ≠ [108,101,116]) (right : Stream) :
    [[Look.word [[108,101,116]],.word [[91]]]].any (fun seq => ahead seq (t :: right)) = false := by
  simp [ahead,notLet]

theorem for_path (site : Sensitive t u)
    (a : x.text.map Fin.val = [102,111,114]) (b : y.text.map Fin.val = [40]) :
    Possible c t right env parent (.call .ForStatement args :: body) [x,y] := by
  by_cases letToken : t.text.map Fin.val = [108,101,116]
  · apply Possible.enter (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) (by trivial)
    apply Possible.word a
    apply Possible.word b
    iterate 2 apply Possible.enter (r := ⟨[],_,.always⟩) (.head _) (by simp) (by trivial)
    exact ⟨_,_,.word letToken⟩
  · apply Possible.enter (r := ⟨[],_,.always⟩) (.head _) (by simp) (by trivial)
    apply Possible.word a
    apply Possible.word b
    apply Possible.look (skip_let letToken right)
    obtain ⟨_,_,d⟩ := expression (body := []) (c := c) (right := right) (env := bindArgs c env args)
      (parent := childRole parent .ForStatement) (args := [.off .In,.pass .Yield,.pass .Await]) site
    exact ⟨_,_,.take d⟩

private theorem for_in (r : Rule) (h : r ∈ rulesForInOfStatement) :
    r ∈ productions c .ForInOfStatement := List.mem_append_left _ h

theorem for_in_path (site : Sensitive t u) {x y : Token}
    (a : x.text.map Fin.val = [102,111,114]) (b : y.text.map Fin.val = [40]) :
    Possible c t right env parent (.call .ForInOfStatement args :: body) [x,y] := by
  by_cases letToken : t.text.map Fin.val = [108,101,116]
  · apply Possible.enter (r := ⟨[],_,.always⟩) (for_in _ (.tail _ (.tail _ (.head _)))) (by simp) (by trivial)
    apply Possible.word a
    apply Possible.word b
    iterate 2 apply Possible.enter (r := ⟨[],_,.always⟩) (.head _) (by simp) (by trivial)
    exact ⟨_,_,.word letToken⟩
  · apply Possible.enter (r := ⟨[],_,.always⟩) (for_in _ (.head _)) (by simp) (by trivial)
    apply Possible.word a
    apply Possible.word b
    apply Possible.look (skip_let letToken right)
    exact lhs_path site

theorem for_await_path (site : Sensitive t u) {x y z : Token}
    (a : x.text.map Fin.val = [102,111,114]) (b : y.text.map Fin.val = [97,119,97,105,116])
    (d : z.text.map Fin.val = [40]) (awaitOK : bindArgs c env args .Await = true) :
    Possible c t right env parent (.call .ForInOfStatement args :: body) [x,y,z] := by
  by_cases letToken : t.text.map Fin.val = [108,101,116]
  · apply Possible.enter (r := ⟨[(.Await,true)],_,.always⟩)
      (for_in _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
      (by simp [awaitOK]) (by trivial)
    apply Possible.word a
    apply Possible.word b
    apply Possible.word d
    apply Possible.look
    · simp [ahead,letToken]
    iterate 2 apply Possible.enter (r := ⟨[],_,.always⟩) (.head _) (by simp) (by trivial)
    exact ⟨_,_,.word letToken⟩
  · apply Possible.enter (r := ⟨[(.Await,true)],_,.always⟩)
      (for_in _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      (by simp [awaitOK]) (by trivial)
    apply Possible.word a
    apply Possible.word b
    apply Possible.word d
    apply Possible.look
    · simp [ahead,letToken]
    exact lhs_path site

end Ecma262.Grammar.LexicalDeterminism
