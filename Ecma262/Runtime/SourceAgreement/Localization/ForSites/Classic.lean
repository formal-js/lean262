module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Tail
public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites.Overlap

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Layouts Nesting Chains

def NotLet (ts : Stream) :=
  ∀ a b more, ts = a :: b :: more → a.text.map Fin.val = letWord → b.text.map Fin.val ≠ [91]

inductive Init (c : Config) (env : Env) : Stream → View → Prop
  | expr (p : Maybe c env noIn pre) (w : t.text.map Fin.val = [59]) (look : NotLet (pre ++ [t])) :
      Init c env (pre ++ [t]) (optional c env noIn pre ++ [word])
  | var (key : t.text.map Fin.val = varWord)
      (lic : Licensed c .VariableDeclarationList (bindArgs c env noIn) pre rest xs)
      (w : semi.text.map Fin.val = [59]) :
      Init c env (t :: (pre ++ [semi])) [word,part c env .VariableDeclarationList noIn pre,word]
  | lex (lic : Licensed c .LexicalDeclaration (bindArgs c env noIn) ts rest xs) :
      Init c env ts [part c env .LexicalDeclaration noIn ts]

theorem Init.semi (p : Init c env ts v) : Statements.Semi ts := by
  cases p with
  | expr h w _ =>
    rcases h with rfl | ⟨_,_,lic⟩
    · exact Statements.Semi.last (Summary.empty 1) (by decide) w
    exact Statements.Semi.single lic rfl rfl (by decide) w
  | var key lic w =>
    rename_i _ _ _ t _
    have s := Summary.one t
    rw [stamp,key] at s
    exact Statements.Semi.last (s.append (summary lic rfl) (low := 1) (final := 0) (by decide))
      (by decide) w
  | lex p => exact Statements.Semi.lexical p

theorem noVar (p : Maybe c env noIn pre) (w : t.text.map Fin.val = [59])
    (k : u.text.map Fin.val = varWord) (e : pre ++ [t] = u :: tail) : False := by
  rcases p with rfl|⟨_,_,lic⟩
  · cases e;rw [w] at k;contradiction
  obtain ⟨a,_,rfl,h,_⟩ := leading lic (by decide)
  cases e
  rw [spellingOf,k] at h
  contradiction

theorem noWord (p : Licensed c .LexicalDeclaration env (t :: tail) rest xs)
    (k : t.text.map Fin.val = varWord ∨ t.text.map Fin.val = [59]) : False := by
  obtain ⟨_,_,e,h⟩ := Statements.Heads.lead p (by decide)
  cases e
  have h' : Statements.Heads.start t = .ExpressionStatement := List.mem_singleton.mp h
  rcases k with e|e <;> rw [Statements.Heads.start,spellingOf,e] at h' <;> contradiction

theorem noLex (p : Maybe c env noIn pre) (w : t.text.map Fin.val = [59])
    (look : NotLet (pre ++ [t])) (q : Licensed c .LexicalDeclaration (bindArgs c env noIn)
      (pre ++ [t]) rest xs) : False := by
  rcases p with rfl|⟨_,_,lic⟩
  · exact noWord q (.inr w)
  exact Statements.noLexical lic w q rfl look

theorem Init.unique (p : Init c env ts x) (q : Init c env ts y) : x = y := by
  generalize h : ts = us at q
  cases p with
  | expr p w look =>
    cases q with
    | expr _ _ _ =>
      cases (List.append_inj' h rfl).1
      rfl
    | var key _ _ => exact (noVar p w key h).elim
    | lex lic => cases h;exact (noLex p w look lic).elim
  | var key lic w =>
    cases q with
    | expr p v _ => exact (noVar p v key h.symm).elim
    | var _ _ _ =>
      cases (List.append_inj' (List.cons.inj h).2 rfl).1
      rfl
    | lex q => cases h;exact (noWord q (.inl key)).elim
  | lex lic =>
    cases q with
    | expr p w look => cases h;exact (noLex p w look lic).elim
    | var key _ _ => cases h;exact (noWord lic (.inl key)).elim
    | lex _ => cases h;rfl

def Classic (c : Config) (env : Env) (ts rest : Stream) (v : View) :=
  ∃ f op pre tail front, ts = f :: op :: (pre ++ tail) ∧ Init c env pre front ∧
    ∃ d : Der c env middle tail rest, v = word :: word :: (front ++ view d.forest)

theorem classic (p : Licensed c .ForStatement env ts rest xs) :
    Classic c env (ts ++ rest) rest (view xs) := by
  obtain ⟨r,m,_,_,d,rfl⟩ := p
  generalize ts ++ rest = whole at d ⊢
  change _ ∈ rulesForStatement at m
  simp only [rulesForStatement,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases d with
    | word _ a =>
      cases a with
      | word _ b =>
        cases b with
        | look h next =>
          let q : Der _ _ (semiOpt noIn middle) _ _ := next
          obtain ⟨pre,t,tail,eq,w,_,valid,e,k⟩ := throughSemi q
          have no : NotLet (pre ++ [t]) := by
            intro u v more s first second
            rw [eq,s] at h
            simp [ahead,first,letWord,second] at h
          refine ⟨_,_,_,_,_,by rw [eq],.expr valid w no,e,?_⟩
          simp only [List.append_assoc,List.singleton_append]
          exact congrArg (fun z => word :: word :: z) k
  · cases d with
    | word _ a =>
      cases a with
      | word _ b =>
        cases b with
        | word key g =>
          cases g with
          | call mem en sub ok more =>
            cases more with
            | word w last =>
              refine ⟨_,_,_,_,_,by rw [List.cons_append,List.append_assoc,List.singleton_append],.var key ⟨_,mem,en,ok,sub,rfl⟩ w,last,rfl⟩
  · cases d with
    | word _ a =>
      cases a with
      | word _ b =>
        cases b with
        | call mem en sub ok last => exact ⟨_,_,_,_,_,rfl,.lex ⟨_,mem,en,ok,sub,rfl⟩,last,rfl⟩

theorem classicStable : Statements.Stable .ForStatement := by
  intro c env ts rest xs ys p q
  obtain ⟨_,_,_,_,_,a,k,d,x⟩ := classic p
  obtain ⟨_,_,_,_,_,b,l,e,y⟩ := classic q
  have eq := (List.cons.inj (List.cons.inj (a.symm.trans b)).2).2
  cases k.semi.unique l.semi eq
  cases List.append_cancel_left eq
  apply same
  rw [x,y,k.unique l,middleUnique d e]

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
