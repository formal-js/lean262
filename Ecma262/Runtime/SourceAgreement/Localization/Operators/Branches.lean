module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Find

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators
open Grammar Categories Nesting Layouts Chains

inductive Site
  | alone
  | word (isPrivate : Bool) (spelling : Word)
  | multiplication
  deriving DecidableEq

def index : List Atom → Site
  | [.call _ _] => .alone
  | [.call _ _,.word w,_] => .word false w
  | [.token _ _,.word w,_] => .word true w
  | _ => .multiplication

def firstPrivate (ts : Stream) (n : Nat) :=
  match n,ts with
  | 1,t :: _ => kind (spellingOf t) == Categories.Kind.privateName
  | _,_ => false

def location (w : Bool) (k : Nat) (ts : Stream) : Site × List Nat :=
  match last w (k+1) ts with
  | none => (.alone,[ts.length])
  | some n =>
    let op := (ts[n]?.map spellingOf).getD []
    let site := if k = 4 then .multiplication else .word (firstPrivate ts n) op
    (site,[n,1,ts.length - (n+1)])

theorem locate (x : Operand w xs) (op : Operator w k t) (y : Tail w (k+1) ys) :
    location w k (xs ++ t :: ys) =
      (if k = 4 then .multiplication else .word (firstPrivate (xs ++ t :: ys) xs.length)
        (spellingOf t), [xs.length,1,ys.length]) := by
  simp [location,found x op y]
  omega

theorem leftPlain (p : Licensed c nt env xs rest children) (m : nt ∈ audience) :
    firstPrivate (xs ++ ys) xs.length = false := by
  cases xs with
  | nil => rfl
  | cons t tail =>
    cases tail with
    | nil =>
      exact Bool.eq_false_iff.mpr (fun e => noPrivate p m rfl (beq_iff_eq.mp e))
    | cons => rfl

def valid (nt : NT) (args : List Argument) :=
  audience.contains nt && starts nt .need && endMode nt == .complete &&
    nt != .CoverAwaitExpressionAndAwaitUsingDeclarationHead &&
    (args == Holes.args || args == [.pass .In,.pass .Yield,.pass .Await] ||
     args == [.on .In,.pass .Yield,.pass .Await])

def opWord (k : Nat) (text : Word) :=
  (physical text).1 == 0 && [false,true].all fun w => action w .complete (identify text) == (.need,k)

def proper (k : Nat) : List Atom → Bool
  | [.call nt args] => valid nt args && levelOf nt == k+1
  | [.call nt a,.word word,.call sub b] =>
    valid nt a && valid sub b && levelOf sub == k+1 && k != 4 && opWord k word
  | [.call nt a,.call .MultiplicativeOperator [],.call sub b] =>
    valid nt a && valid sub b && levelOf sub == k+1 && k == 4
  | [.token .PrivateIdentifier [],.word word,.call sub b] =>
    valid sub b && levelOf sub == k+1 && k != 4 && opWord k word
  | _ => false

private theorem properties (p : Licensed c nt (bindArgs c env args) ts rest xs)
    (h : valid nt args) :
    Operand (env .Await) ts ∧ Tail (env .Await) (levelOf nt) ts ∧ nt ∈ audience := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨m,entry⟩,done⟩,other⟩,pass⟩ := h
  have align : Aligned (env .Await) nt (bindArgs c env args) := by
    refine ⟨fun e => (other e).elim,fun _ => ?_⟩
    rcases pass with (rfl|rfl)|rfl <;> rfl
  exact ⟨left p m align entry done,right p m align entry done,m⟩

theorem opOfWord (w : Bool) (h : opWord k word) (eq : spellingOf t = word) :
    Operator w k t := by
  obtain ⟨balance,actions⟩ := Bool.and_eq_true_iff.mp h
  unfold Operator
  change (physical (spellingOf t)).1 = 0 ∧ _
  rw [eq]
  exact ⟨beq_iff_eq.mp balance,beq_iff_eq.mp (List.all_eq_true.mp actions _ (by cases w <;> decide))⟩

private theorem multiplicative (p : Licensed c .MultiplicativeOperator env ts rest xs) (w : Bool) :
    ∃ t, ts = [t] ∧ Operator w 4 t := by
  obtain ⟨_,m,h⟩ := layout rfl p
  rw [←p.span]
  change _ ∈ ([[42],[47],[37]] : List Word).map (fun op => [Atom.word op]) at m
  obtain ⟨op,mem,rfl⟩ := List.mem_map.mp m
  have all : ([[42],[47],[37]] : List Word).all (opWord 4) = true := rfl
  obtain ⟨t,_,rfl,e,tail⟩ := Holes.stripWord h
  cases tail
  exact ⟨t,rfl,opOfWord w (List.all_eq_true.mp all _ mem) e⟩


private theorem privateName (p : Parse c .PrivateIdentifier [] (input t.text)) (w : Bool) :
    Operand w [t] ∧ kind (spellingOf t) = .privateName := by
  have cat : TokenCategory .PrivateIdentifier := by unfold TokenCategory;decide
  obtain ⟨zero,seen⟩ := tokenInfo cat p
  have lbl : identify (spellingOf t) = .privateName := List.mem_singleton.mp seen
  have plain : kind (spellingOf t) = .privateName := List.mem_singleton.mp (Categories.member cat p)
  refine ⟨⟨?_,?_⟩,plain⟩
  · change 0 + (stamp t).1 = 0
    rw [zero];rfl
  · change (advance w initial t).mode = .complete
    simp [advance,lbl,initial,action]

theorem project (p : Fits c env row xs) (h : Supplied c xs rest) (check : proper k row) :
    (index row,xs.map width) = location (env .Await) k (xs.flatMap Node.span) := by
  unfold proper at check
  split at check
  · obtain ⟨ok,lvl⟩ := Bool.and_eq_true_iff.mp check
    cases p with
    | call _ lic tail =>
      cases tail
      have safe := (properties lic ok).2.1
      rw [beq_iff_eq.mp lvl] at safe
      simp [location,Node.span,safe.absent,index,width]
  · simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at check
    obtain ⟨⟨⟨⟨a,b⟩,lvl⟩,not4⟩,op⟩ := check
    cases p with
    | call _ outer more =>
      obtain ⟨t,_,rfl,eq,end'⟩ := Holes.stripWord more
      cases end' with
      | call _ inner tail =>
        cases tail
        obtain ⟨l,_,mem⟩ := properties outer a
        have r := (properties inner b).2.1
        rw [lvl] at r
        have found := locate l (opOfWord _ op eq) r
        rw [ite_eq_right not4,leftPlain outer mem,spellingOf,eq] at found
        simpa [Node.span,index,width] using found.symm
  · simp only [Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨⟨⟨a,b⟩,lvl⟩,rfl⟩ := check
    cases p with
    | call _ outer more =>
      cases more with
      | call _ symbol last =>
        cases last with
        | call _ inner tail =>
          cases tail
          obtain ⟨t,rfl,op⟩ := multiplicative symbol (env .Await)
          have r := (properties inner b).2.1
          rw [lvl] at r
          have found := locate (properties outer a).1 op r
          simpa [Node.span,index,width] using found.symm
  · simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at check
    obtain ⟨⟨⟨b,lvl⟩,not4⟩,op⟩ := check
    cases p with
    | token more =>
      obtain ⟨t,_,rfl,e,last⟩ := Holes.stripWord more
      cases last with
      | call _ inner tail =>
        cases tail
        cases h.head with
        | token _ parsed =>
          obtain ⟨l,word⟩ := privateName parsed (env .Await)
          have r := (properties inner b).2.1
          rw [lvl] at r
          have found := locate l (opOfWord _ op e) r
          rw [ite_eq_right not4,spellingOf,e] at found
          simpa [Node.span,index,width,firstPrivate,word] using found.symm
  · contradiction


private theorem uniqueSite {all : List (List Atom)} (checked : (all.map index).Nodup) (l : x ∈ all) (r : y ∈ all)
    (eq : index x = index y) : x = y := by
  induction all with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨no,k⟩ := List.nodup_cons.mp checked
    rcases List.mem_cons.mp l with rfl|u <;> rcases List.mem_cons.mp r with rfl|v
    · rfl
    · exact (no (eq.symm ▸ List.mem_map_of_mem (f := index) v)).elim
    · exact (no (eq ▸ List.mem_map_of_mem (f := index) u)).elim
    · exact ih k u v

theorem sound (syn : LexicalAudit.syntactic nt)
    (checked : (rows c nt).all (proper k)) (distinct : ((rows c nt).map index).Nodup) :
    Residual.Safe c n m d nt := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  have first := project a (p.children syn) (List.all_eq_true.mp checked _ l)
  have second := project b (q.children syn) (List.all_eq_true.mp checked _ r)
  rw [p.span] at first
  rw [q.span] at second
  obtain ⟨op,sizes⟩ := Prod.mk.inj (first.trans second.symm)
  exact bad.elim (fun h => h.1 (uniqueSite distinct l r op)) (fun h => h.2.2 sizes)

set_option smartUnfolding false
set_option maxRecDepth 8192

theorem multiplicativeExpression (c : Config) (n m d : Nat) :
    Residual.Safe c n m d .MultiplicativeExpression :=
  sound (k := 4) rfl rfl (by change ([Site.alone,.multiplication]).Nodup;decide)

theorem additiveExpression (c : Config) (n m d : Nat) :
    Residual.Safe c n m d .AdditiveExpression :=
  sound (k := 3) rfl rfl (by
    change ([Site.alone,.word false [43],.word false [45]]).Nodup
    decide)

theorem relationalExpression (c : Config) (n m d : Nat) :
    Residual.Safe c n m d .RelationalExpression :=
  sound (k := 1) rfl rfl (by
    change ([Site.alone,.word false [60],.word false [62],.word false [60,61],
      .word false [62,61],.word false [105,110,115,116,97,110,99,101,111,102],
      .word false [105,110],.word true [105,110]]).Nodup
    decide +kernel)



end Ecma262.Runtime.SourceAgreement.Localization.Operators

namespace Ecma262.Runtime.SourceAgreement.Localization.Arithmetic
open Grammar Operators Residual SourceRejection SourceCode

def selected : NT → Bool
  | .MultiplicativeExpression | .AdditiveExpression | .RelationalExpression => true
  | _ => false

theorem selectedSound (yes : selected nt = true) : Safe c n m d nt := by
  unfold selected at yes
  split at yes
  · exact multiplicativeExpression _ _ _ _
  · exact additiveExpression _ _ _ _
  · exact relationalExpression _ _ _ _
  · contradiction

def active (c : Config) (n m d : Nat) :=
  (Chains.active c n m d).filter fun nt => !selected nt

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (active (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Chains.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d => (bad n m d).refine _ fun _ yes => selectedSound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Arithmetic
