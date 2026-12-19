module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Head

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Layouts Nesting Chains

def rhsNT (ofLoop : Bool) : NT := if ofLoop then .AssignmentExpression else .Expression

def rhs (mode : Bool) := Atom.call (rhsNT mode) withIn :: finish
def joint (mode : Bool) := .word (opWord mode) :: rhs mode

def Right (c : Config) (env : Env) (t : Token) (ts rest : Stream) (v : View) :=
  ∃ pre close body, ts = pre ++ close :: (body ++ rest) ∧ Balanced pre ∧ Close close ∧
    v = word :: part c env (rhsNT (decide (spellingOf t = ofWord))) withIn pre ::
      suffix c env body

theorem Right.unique (p : Right c env t ts rest x) (q : Right c env t ts rest y) : x = y := by
  obtain ⟨_,_,_,rfl,b,h,rfl⟩ := p
  obtain ⟨_,_,_,eq,a,k,rfl⟩ := q
  obtain ⟨rfl,e⟩ := b.split a h k eq
  cases List.append_cancel_right e
  rfl

theorem afterHead (d : Der c env (joint mode) ts rest) :
    ∃ op tail, ts = op :: tail ∧ spellingOf op = opWord mode ∧
      Right c env op tail rest (view d.forest) := by
  unfold joint rhs at d
  cases d with
  | word w next =>
    cases next with
    | call m en sub ok more =>
      have lic : Licensed _ (rhsNT mode) _ _ _ _ := ⟨_,m,en,ok,sub,rfl⟩
      have syn : LexicalAudit.syntactic (rhsNT mode) := by cases mode <;> rfl
      have zero : delta (rhsNT mode) = 0 := by cases mode <;> rfl
      obtain ⟨t,body,eq,h,v⟩ := closing more
      refine ⟨_,_,rfl,w,_,t,body,by rw [eq],⟨Enclosure.nonnegative syn lic,
        (summary lic syn).balance.trans zero⟩,h,?_⟩
      rw [opUnique w,←v];rfl

def Content (c : Config) (env : Env) (ts rest : Stream) (v : View) :=
  ∃ pre t tail x y, ts = pre ++ t :: tail ∧ Head c env pre t tail x ∧
    Right c env t tail rest y ∧ v = x ++ y

theorem Content.unique (p : Content c env ts rest x) (q : Content c env ts rest y) : x = y := by
  obtain ⟨_,_,_,_,_,rfl,a,h,rfl⟩ := p
  obtain ⟨_,_,_,_,_,eq,b,k,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := a.unique b eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj (List.append_cancel_left eq)
  cases h.unique k
  rfl

def leftRow (mode : Bool) :=
  Atom.call .LeftHandSideExpression Holes.args :: joint mode

def varRow (mode : Bool) :=
  Atom.word varWord :: Atom.call .ForBinding bindPattern :: joint mode

def declRow (mode : Bool) :=
  Atom.call .ForDeclaration (usingArg mode) :: joint mode

def annexRow :=
  Atom.word varWord :: Atom.call .BindingIdentifier Holes.args ::
    Atom.call .Initializer noIn :: joint false

def NoLet (ts : Stream) := ∀ t more, ts = t :: more → spellingOf t ≠ letWord

theorem leftHead (d : Der c env (leftRow mode) ts rest)
    (look : if mode then NoLet ts else NotLet ts) :
    Content c env ts rest (view d.forest) := by
  unfold leftRow at d
  cases d with
  | call m en sub ok more =>
    have lic : Licensed _ .LeftHandSideExpression _ _ _ _ := ⟨_,m,en,ok,sub,rfl⟩
    obtain ⟨t,tail,rfl,w,y⟩ := afterHead more
    refine ⟨_,t,tail,_,_,rfl,.lhs ⟨⟨_,_,lic⟩,opYes w,?_,?_⟩,y,rfl⟩
    · cases mode with
      | false => exact look
      | true =>
        rw [ite_eq_left rfl] at look
        exact fun a b more eq k => (look a (b::more) eq k).elim
    · rintro a b rfl key
      cases mode with
      | false => rw [w];decide
      | true =>
        rw [ite_eq_left rfl] at look
        exact (look _ _ rfl key).elim

theorem varHead (d : Der c env (varRow mode) ts rest) :
    Content c env ts rest (view d.forest) := by
  unfold varRow at d
  cases d with
  | word key next =>
    cases next with
    | call m en sub ok more =>
      have lic : Licensed _ .ForBinding _ _ _ _ := ⟨_,m,en,ok,sub,rfl⟩
      obtain ⟨t,tail,rfl,w,y⟩ := afterHead more
      exact ⟨_,t,tail,_,_,rfl,.var key (.bare (bindingUnit lic) (opYes w)),y,rfl⟩

theorem declHead (d : Der c env (declRow mode) ts rest)
    (look : mode = true → NoUsingOf ts) :
    Content c env ts rest (view d.forest) := by
  unfold declRow at d
  cases d with
  | call m en sub ok more =>
    have lic : Licensed _ .ForDeclaration _ _ _ _ := ⟨_,m,en,ok,sub,rfl⟩
    obtain ⟨t,tail,rfl,w,y⟩ := afterHead more
    refine ⟨_,t,tail,_,_,rfl,.decl (declaration lic look),y,?_⟩
    rw [declared,opUnique w];rfl

/-- The extra non-strict Annex B alternative has a BindingIdentifier
followed by an Initializer with the In parameter switched off. -/
theorem annexHead (d : Der c env annexRow ts rest) :
    Content c env ts rest (view d.forest) := by
  unfold annexRow at d
  cases d with
  | word key next =>
    cases next with
    | call m en sub ok more =>
      have lic : Licensed _ .BindingIdentifier _ _ _ _ := ⟨_,m,en,ok,sub,rfl⟩
      cases more with
      | call m' en' sub' ok' last =>
        have ini : Licensed _ .Initializer _ _ _ _ := ⟨_,m',en',ok',sub',rfl⟩
        obtain ⟨t,tail,rfl,w,y⟩ := afterHead last
        refine ⟨_,t,tail,_,_,by rw [List.cons_append,List.append_assoc],
          .var key (.annex (bindingName lic) (initial ini) (NoIn.init ini) w),y,rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
