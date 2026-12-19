module

public import Ecma262.Runtime.JSONAgreement.Delimiters

@[expose] public section

namespace Ecma262.Runtime.JSONAgreement
open Grammar SourceAgreement.Localization Supplemental

set_option maxRecDepth 8192

variable {ts rest : Stream} {nt childNT : NT} {env subenv : Env} {args : List Argument}
  {x y : Node} {xs ys : List Node}

/-- Uniqueness of the fully refined result at this exact token interval.
The suffix is retained because lookahead can inspect it. Distinct primary
derivations are allowed if the supplemental grammar identifies them. -/
def Determined (nt : NT) (env : Env) (ts rest : Stream) : Prop :=
  ∀ ⦃xs ys : List Node⦄ ⦃x y : Node⦄,
    Licensed {} nt env ts rest xs → Licensed {} nt env ts rest ys →
    FullyRefines {} (.production nt ts env xs) x →
    FullyRefines {} (.production nt ts env ys) y → x = y

def Direct (nt : NT) (env : Env) (childNT : NT) (subenv : Env) (ts rest : Stream) : Prop :=
  ∀ ⦃xs⦄, Licensed {} nt env ts rest xs →
    ∃ kids, xs = [.production childNT ts subenv kids] ∧ Licensed {} childNT subenv ts rest kids

theorem family (h : Refines {} (.production nt ts env xs) y) :
    ∃ ys, y = .production nt ts env ys ∧ xs.map Node.span = ys.map Node.span := by
  have spans := h.childSpans
  cases h <;> exact ⟨_,rfl,spans⟩

theorem one (h : FullyRefines {} (.production nt ts env [x]) y) :
    ∃ z, y = .production nt ts env [z] ∧
      Child {} (request (.production nt ts env [x])) 0 x z ∧ fullyRefined z = true := by
  obtain ⟨_ | ⟨z,_ | ⟨w,zs⟩⟩,rfl,spans⟩ := family h.refines <;> try simp at spans
  exact ⟨z,rfl,child h (i := 0) rfl rfl,((complete_iff _).mp h.complete).2 _ (.head _)⟩

theorem Direct.transfer (route : Direct nt env childNT subenv ts rest)
    (plain : ∀ kids, request (.production nt ts env [.production childNT ts subenv kids]) = none)
    (det : Determined childNT subenv ts rest) : Determined nt env ts rest := by
  intro xs ys x y a b first second
  obtain ⟨_,rfl,left⟩ := route a
  obtain ⟨_,rfl,right⟩ := route b
  obtain ⟨_,rfl,u,ru⟩ := one first
  obtain ⟨_,rfl,v,rv⟩ := one second
  rw [plain] at u v
  rw [det left right ⟨u,ru⟩ ⟨v,rv⟩]

theorem singleCall (d : Derivation {} (productions {}) env [.call childNT args]
    (ts ++ rest) rest) :
    ∃ kids, d.forest = [.production childNT ts (bindArgs {} env args) kids] ∧
      Licensed {} childNT (bindArgs {} env args) ts rest kids := by
  generalize eq : ts ++ rest = src at d
  cases d with
  | call row enabled sub check next =>
    cases next
    cases List.append_cancel_right eq
    exact ⟨_,rfl,_,row,enabled,check,sub,rfl⟩

/-- Kernel reduction of the finite grammar table chooses the one
surviving production after the parenthesis and FIRST exclusions. -/
def Only (nt childNT : NT) (args : List Argument) : Prop :=
  ((productions {} nt).filter fun r => !reject r.rhs) = [⟨[],[.call childNT args],.always⟩]

theorem Only.direct (pair : Pair ts) (route : Only nt childNT args) :
    Direct nt env childNT (bindArgs {} env args) ts rest := by
  rintro xs ⟨r,row,_,_,d,rfl⟩
  have usable : (!reject r.rhs) = true := by
    cases bad : reject r.rhs
    · rfl
    · exact False.elim (rejected d bad pair rfl)
  have mem : r ∈ ((productions {} nt).filter fun a => !reject a.rhs) :=
    List.mem_filter.mpr ⟨row,usable⟩
  rw [route,List.mem_singleton] at mem
  subst r
  exact singleCall d

theorem Only.transfer (pair : Pair ts) (route : Only nt childNT args)
    (plain : ∀ kids,
      request (.production nt ts env [.production childNT ts (bindArgs {} env args) kids]) = none)
    (det : Determined childNT (bindArgs {} env args) ts rest) :
    Determined nt env ts rest :=
  (Only.direct pair route).transfer plain det

def Grouped (env : Env) (ts : Stream) : Prop :=
  ∀ (p q : Parse {} .ParenthesizedExpression (arrowArgs env) ts) ⦃x y⦄,
    FullyRefines {} (root p) x → FullyRefines {} (root q) y → x = y

theorem primary (pair : Pair ts) (det : Grouped env ts) :
    Determined .PrimaryExpression env ts rest := by
  have direct : Direct .PrimaryExpression env .CoverParenthesizedExpressionAndArrowParameterList
      (bindArgs {} env [.pass .Yield,.pass .Await]) ts rest := Only.direct pair rfl
  intro xs ys x y a b first second
  obtain ⟨_,rfl,_⟩ := direct a
  obtain ⟨_,rfl,_⟩ := direct b
  obtain ⟨_,rfl,u,ru⟩ := one first
  obtain ⟨_,rfl,v,rv⟩ := one second
  obtain ⟨_,_,p,left⟩ := u
  obtain ⟨_,_,q,right⟩ := v
  rw [det p q ⟨left,ru⟩ ⟨right,rv⟩]

def clear : Env := fun _ => false
def inner : Env := bindArgs {} clear [.on .In]

theorem expression (pair : Pair ts) (det : Grouped clear ts) :
    Determined .Expression inner ts rest := by
  iterate 20
    refine Only.transfer pair rfl (fun _ => rfl) ?_
  exact primary pair det

variable {l r : Token}

def surround (lp : Option Token) (z : Node) (rp : Token) : List Node :=
  match lp with
  | none => [z,.terminal [rp]]
  | some t => [.terminal [t],z,.terminal [rp]]

theorem mark {t : Token} {i : Nat} (h : FullyRefines {} x y)
    (none : request x = none) (fromX : x.children[i]? = some (.terminal [t]))
    (toY : y.children[i]? = some z) : z = .terminal [t] := by
  have same := child h fromX toY
  rw [none] at same
  change Refines {} (.terminal [t]) z at same
  cases same
  rfl

theorem between {i : Nat} (h : FullyRefines {} x y)
    (absent : request x = none) (fromX : x.children[i]? = some a)
    (toY : y.children[i]? = some b) : FullyRefines {} a b := by
  have same := child h fromX toY
  rw [absent] at same
  exact ⟨same,((complete_iff _).mp h.complete).2 _ (List.mem_of_getElem? toY)⟩

theorem surround_refined {lp : Option Token}
    (h : FullyRefines {} (.production nt ts env (surround lp x r)) y)
    (absent : request (.production nt ts env (surround lp x r)) = none) :
    ∃ out, y = .production nt ts env (surround lp out r) ∧ FullyRefines {} x out := by
  obtain ⟨ys,rfl,spans⟩ := family h.refines
  cases lp with
  | none =>
    rcases ys with _|⟨u,_|⟨v,_|⟨w,ys⟩⟩⟩ <;> try simp [surround] at spans
    have last : v = .terminal [r] := mark h absent (i := 1) rfl rfl
    subst v
    exact ⟨u,rfl,between h absent (i := 0) rfl rfl⟩
  | some t =>
    rcases ys with _|⟨u,_|⟨v,_|⟨w,_|⟨a,ys⟩⟩⟩⟩ <;> try simp [surround] at spans
    have first : u = .terminal [t] := mark h absent (i := 0) rfl rfl
    have last : w = .terminal [r] := mark h absent (i := 2) rfl rfl
    subst u w
    exact ⟨v,rfl,between h absent (i := 1) rfl rfl⟩

abbrev inArgs : List Argument := [.on .In,.pass .Yield,.pass .Await]

theorem readExpression {e : Env} {punct : List Nat} (d : Derivation {} (productions {}) e
    [.call .Expression inArgs,.word punct] (ts ++ [r]) [])
    (eq : bindArgs {} e inArgs = inner) :
    ∃ kids, d.forest = surround none (.production .Expression ts inner kids) r ∧
      Licensed {} .Expression inner ts [r] kids := by
  generalize full : ts ++ [r] = src at d
  cases d with
  | call row enabled sub check next =>
    cases next with
    | word sign done =>
      cases done
      have halves := List.append_inj' full (by rfl)
      obtain ⟨a,b⟩ := halves
      cases b
      subst ts
      rw [←eq]
      exact ⟨_,rfl,_,row,enabled,check,sub,rfl⟩

theorem licensed_root (d : Parse {} nt args ts) :
    ∃ xs, root d = .production nt ts (bindArgs {} clear args) xs ∧
      Licensed {} nt (bindArgs {} clear args) ts [] xs := by
  cases d with
  | call row enabled sub check next =>
    cases next
    refine ⟨_,rfl,_,row,enabled,?_,?_⟩
    · rw [List.append_nil]
      exact check
    · rw [List.append_nil]
      exact ⟨sub,rfl⟩

theorem grouped (det : Determined .Expression inner ts [r]) :
    Grouped clear (l :: (ts ++ [r])) := by
  have shape (p : Parse {} .ParenthesizedExpression (arrowArgs clear) (l :: (ts ++ [r]))) :
      ∃ kids, root p = .production .ParenthesizedExpression (l :: (ts ++ [r])) clear
        (surround (some l) (.production .Expression ts inner kids) r) ∧
        Licensed {} .Expression inner ts [r] kids := by
    obtain ⟨_,rootEq,row,mem,_,_,sub,rfl⟩ := licensed_root p
    change _ ∈ rulesParenthesizedExpression at mem
    cases List.mem_singleton.mp mem
    rw [rootEq]
    generalize source : (l :: (ts ++ [r])) ++ [] = start at sub
    cases sub with
    | word _ rest =>
      rw [List.append_nil] at source
      cases source
      obtain ⟨kids,form,ok⟩ := readExpression rest (by funext p; cases p <;> rfl)
      exact ⟨kids,by rw [Derivation.forest,form,show bindArgs {} clear (arrowArgs clear) = clear by funext p;cases p <;> rfl];rfl,ok⟩
  intro p q x y a b
  obtain ⟨_,left,u⟩ := shape p
  obtain ⟨_,right,v⟩ := shape q
  rw [left] at a
  rw [right] at b
  obtain ⟨_,rfl,h⟩ := surround_refined a rfl
  obtain ⟨_,rfl,k⟩ := surround_refined b rfl
  rw [det u v h k]

end Ecma262.Runtime.JSONAgreement
