module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Classic
public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.NoIn

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Layouts Nesting Chains

def inWord := [105,110]
def ofWord := [111,102]
def bindPattern := [Argument.pass .Yield,.pass .Await,.on .Pattern]
def usingArg (ofLoop : Bool) :=
  [Argument.pass .Yield,.pass .Await,if ofLoop then .on .Using else .off .Using]

structure UnitSpan (ts : Stream) : Prop where
  whole : Enclosure.Whole ts
  zero : depth ts = 0

theorem UnitSpan.unique (a : UnitSpan ts) (b : UnitSpan us)
    (eq : ts ++ rest = us ++ tail) : ts = us := a.whole.unique b.whole a.zero b.zero eq

theorem bindingUnit (p : Licensed c .ForBinding env ts rest xs) : UnitSpan ts :=
  ⟨Enclosure.intact p rfl (n := 2) rfl,(summary p rfl).balance⟩

theorem bindingName (p : Licensed c .BindingIdentifier env ts rest xs) : UnitSpan ts :=
  ⟨Enclosure.intact p rfl (n := 1) rfl,(summary p rfl).balance⟩

theorem bindingStart (p : Licensed c .ForBinding env ts rest xs) :
    ∃ t more, ts = t :: more ∧ Start (env .Pattern) t := by
  obtain ⟨r,m,en,_,d,rfl⟩ := p
  change _ ∈ rulesForBinding at m
  simp only [rulesForBinding,List.mem_cons,List.not_mem_nil,or_false] at m
  generalize e : ts ++ rest = all at d
  rcases m with rfl|rfl
  · cases d with
    | call mem active sub ok more =>
      cases more
      cases List.append_cancel_right e
      obtain ⟨_,rfl,k⟩ := name ⟨_,mem,active,ok,sub,rfl⟩
      exact ⟨_,_,rfl,.inl k⟩
  · cases d with
    | call mem active sub ok more =>
      cases more
      cases List.append_cancel_right e
      obtain ⟨_,_,rfl,k⟩ := patternStart ⟨_,mem,active,ok,sub,rfl⟩
      exact ⟨_,_,rfl,.inr ⟨en _ _ (.head _),k⟩⟩

def NoUsingOf (ts : Stream) :=
  ∀ a b more, ts = a :: b :: more → a.text.map Fin.val = usingWord → b.text.map Fin.val ≠ ofWord

inductive Decl (w : Bool) : Stream → Prop
  | lexical (key : spellingOf t = letWord ∨ spellingOf t = constWord)
      (start : Start true u) (unit : UnitSpan (u :: more)) : Decl w (t :: u :: more)
  | usingName (key : spellingOf t = usingWord) (start : Name u) (guard : spellingOf u ≠ ofWord)
      (unit : UnitSpan (u :: more)) : Decl w (t :: u :: more)
  | awaited (key : spellingOf t = awaitWord) (on : w = true) (unit : UnitSpan more) :
      Decl w (t :: a :: more)

theorem declaration (p : Licensed c .ForDeclaration (bindArgs c env (usingArg ofLoop)) ts rest xs)
    (look : ofLoop = true → NoUsingOf (ts ++ afterDecl)) : Decl (env .Await) ts := by
  obtain ⟨r,m,en,_,d,rfl⟩ := p
  change _ ∈ rulesForDeclaration at m
  simp only [rulesForDeclaration,List.mem_cons,List.not_mem_nil,or_false] at m
  generalize e : ts ++ rest = all at d
  rcases m with rfl|rfl|rfl
  · cases d with
    | call mem act sub ok next =>
      obtain ⟨t,rfl,key⟩ := Ecma262.Runtime.SourceAgreement.Localization.Statements.Overlap.keyword ⟨_,mem,act,ok,sub,rfl⟩
      cases next with
      | call m' en' sub' ok' last =>
        cases last
        have b : Licensed _ .ForBinding _ _ _ _ := ⟨_,m',en',ok',sub',rfl⟩
        obtain ⟨_,_,rfl,start⟩ := bindingStart b
        rw [←List.append_assoc] at e
        cases List.append_cancel_right e
        exact .lexical key start (bindingUnit b)
  · have active := en .Using true (.head _)
    have on : ofLoop = true := by cases ofLoop <;> first | contradiction | rfl
    cases d with
    | word key next =>
      cases next with
      | noLT _ next =>
        cases next with
        | call m' en' sub' ok' last =>
          cases last
          have b : Licensed _ .ForBinding _ _ _ _ := ⟨_,m',en',ok',sub',rfl⟩
          obtain ⟨_,_,rfl,start⟩ := bindingStart b
          rw [←List.cons_append] at e
          cases List.append_cancel_right e
          exact .usingName key (start.resolve_right (by rintro ⟨bad,_⟩;contradiction))
            (look on _ _ _ rfl key) (bindingUnit b)
  · have active := en .Await true (.tail _ (.head _))
    cases d with
    | word key next =>
      cases next with
      | noLT _ next =>
        cases next with
        | word _ next =>
          cases next with
          | noLT _ next =>
            cases next with
            | call m' en' sub' ok' last =>
              cases last
              rw [←List.cons_append,←List.cons_append] at e
              cases List.append_cancel_right e
              exact .awaited key active (bindingUnit ⟨_,m',en',ok',sub',rfl⟩)

theorem Decl.shape (p : Decl w ts) :
    ∃ t mid body, ts = t :: (mid ++ body) ∧ UnitSpan body ∧ spellingOf t ≠ varWord ∧
      mid.length = (if spellingOf t = awaitWord then 1 else 0) := by
  cases p with
  | lexical key _ unit =>
    refine ⟨_,[],_,rfl,unit,?_,?_⟩ <;> rcases key with k|k <;> rw [k] <;> decide
  | usingName key _ _ unit => exact ⟨_,[],_,rfl,unit,by rw [key];decide,by rw [key];decide⟩
  | awaited key _ unit => exact ⟨_,[_],_,rfl,unit,by rw [key];decide,by rw [key];rfl⟩

theorem Decl.unique (p : Decl w ts) (q : Decl w us) (eq : ts ++ x = us ++ y) : ts = us := by
  obtain ⟨_,_,_,rfl,h,_,a⟩ := p.shape
  obtain ⟨_,_,_,rfl,k,_,b⟩ := q.shape
  rw [List.cons_append,List.cons_append] at eq
  obtain ⟨rfl,e⟩ := List.cons.inj eq
  rw [List.append_assoc,List.append_assoc] at e
  obtain ⟨rfl,eqPart⟩ := List.append_inj e (a.trans b.symm)
  cases h.unique k eqPart
  rfl

theorem Decl.noVar (p : Decl w ts) (k : spellingOf t = varWord)
    (eq : ts ++ x = t :: y) : False := by
  obtain ⟨_,_,_,rfl,_,no,_⟩ := p.shape
  cases (List.cons.inj eq).1
  contradiction

def opWord (ofLoop : Bool) := if ofLoop then ofWord else inWord

structure Side (c : Config) (env : Env) (ts : Stream) (op : Token) (tail : Stream) : Prop where
  licensed : ∃ rest xs, Licensed c .LeftHandSideExpression (bindArgs c env Holes.args) ts rest xs
  operator : spellingOf op = inWord ∨ spellingOf op = ofWord
  look : NotLet (ts ++ op :: tail)
  noLetOf : ∀ t more, ts = t :: more → spellingOf t = letWord → spellingOf op ≠ ofWord

theorem Side.leading (p : Side c env ts op tail) :
    ∃ t more, ts = t :: more ∧ clean (punct.contains .LeftHandSideExpression)
      (Operators.identify (spellingOf t)) ∧ (near (spellingOf t) → Second more) ∧
      (env .Await = true → spellingOf t ≠ awaitWord) := by
  obtain ⟨_,_,lic⟩ := p.licensed
  obtain ⟨t,more,rfl,k,h⟩ := ForSites.leading lic (by decide)
  refine ⟨t,more,rfl,k,h,fun on same => ?_⟩
  obtain ⟨_,_,e,not⟩ := Prefixes.lhs lic false
  change (t.text.map Fin.val :: _) = _ at e
  cases e
  change t.text.map Fin.val = _ at same
  change _ ∉ Prefixes.avoid false (env .Await) at not
  rw [same,on] at not
  exact not (by decide)

theorem Side.noVar (p : Side c env ts op tail) (k : spellingOf t = varWord)
    (eq : ts ++ op :: tail = t :: y) : False := by
  obtain ⟨_,_,rfl,ok,_⟩ := p.leading
  cases (List.cons.inj eq).1
  rw [k] at ok
  contradiction

theorem Side.noNext (p : Side c env ts op tail) (key : near (spellingOf t))
    (next : follows (Operators.identify (spellingOf u)))
    (eq : ts ++ op :: tail = t :: u :: y) : u = op ∧ spellingOf op = ofWord := by
  obtain ⟨a,more,rfl,_,h,_⟩ := p.leading
  obtain ⟨rfl,e⟩ := List.cons.inj eq
  cases more with
  | nil =>
    cases e
    refine ⟨rfl,p.operator.resolve_left (fun b => ?_)⟩
    rw [b] at next
    contradiction
  | cons =>
    cases e
    exact Bool.noConfusion ((h key).symm.trans next)

theorem Side.noDecl (p : Side c env ts op tail) (q : Decl (env .Await) us)
    (eq : ts ++ op :: tail = us ++ y) : False := by
  cases q with
  | awaited key on _ =>
    obtain ⟨_,_,rfl,_,_,off⟩ := p.leading
    cases (List.cons.inj eq).1
    exact off on key
  | usingName key start guard _ =>
    obtain ⟨rfl,k⟩ := p.noNext (by rw [key];rfl) (Bool.or_eq_true_iff.mpr (.inl start)) eq
    contradiction
  | lexical key start _ =>
    rcases key with k|k
    · rename_i t u more unit
      have seen : follows (Operators.identify (spellingOf u)) = true := by
        rcases start with name|⟨_,bracket|brace⟩
        · exact Bool.or_eq_true_iff.mpr (.inl name)
        · exact (p.look _ _ _ eq k bracket).elim
        · rw [brace];rfl
      obtain ⟨_,h⟩ := p.noNext (by rw [k];rfl) seen eq
      obtain ⟨_,_,rfl,_⟩ := p.leading
      cases (List.cons.inj eq).1
      exact p.noLetOf _ _ rfl k h
    · obtain ⟨_,_,rfl,ok,_⟩ := p.leading
      cases (List.cons.inj eq).1
      rw [k] at ok
      contradiction

theorem Side.noCross (p : Side c env ts t x) (q : Side c env (ts ++ t :: mid) u y) : False := by
  obtain ⟨_,_,a⟩ := p.licensed
  obtain ⟨_,_,b⟩ := q.licensed
  rcases p.operator with h|h
  · cases ((NoIn.lhs a).stop h mid).symm.trans (NoIn.lhs b).done
  · have name : Name t := by rw [Name,h];rfl
    have accepted {us rest xs} (d : Licensed c .LeftHandSideExpression
        (bindArgs c env Holes.args) us rest xs) : Complete (env .Await) us :=
      ⟨(summary d rfl).balance,contract d (by decide) ⟨by intros;contradiction,fun _ => rfl⟩ rfl⟩
    cases ((accepted a).stop name mid).symm.trans (accepted b).final

theorem Side.unique (p : Side c env ts t x) (q : Side c env us u y)
    (eq : ts ++ t :: x = us ++ u :: y) : ts = us := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,h⟩|⟨extra,rfl,h⟩
  · cases extra with
    | nil => rw [List.append_nil]
    | cons => cases h;exact (p.noCross q).elim
  · cases extra with
    | nil => rw [List.append_nil]
    | cons => cases h;exact (q.noCross p).elim

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
