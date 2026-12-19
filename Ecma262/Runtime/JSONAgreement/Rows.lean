module

public import Ecma262.Runtime.JSONAgreement.Series

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAgreement.Series
open Grammar SourceAgreement.Localization Supplemental

/-- Child-by-child evidence for a production where no replacement
request targets an immediate child. -/
def Kids (xs ys : List Node) : Prop :=
  xs.length = ys.length ∧ ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → FullyRefines {} x y

variable {obj exactTree : Bool} {src part stop rest tail : Stream}
    {t : Token} {x y : Node} {xs ys : List Node} {env : Env}

theorem kids_refine (full : FullyRefines {} (.production nt part env xs) y)
    (none : request (.production nt part env xs) = none) :
    ∃ ys, y = .production nt part env ys ∧ Kids xs ys := by
  obtain ⟨ys,rfl,eq⟩ := family full.refines
  exact ⟨_,rfl,by simpa using congrArg List.length eq,
    fun i _ _ a b => between full none (i := i) a b⟩

theorem Kids.split (proof : Kids (x :: xs) ys) :
    ∃ y tail, ys = y :: tail ∧ FullyRefines {} x y ∧ Kids xs tail := by
  cases ys with
  | nil => cases proof.1
  | cons y tail =>
    exact ⟨_,_,rfl,proof.2 0 _ _ rfl rfl,Nat.succ.inj proof.1,
      fun i => proof.2 (i+1)⟩

theorem Kids.single (proof : Kids [x] ys) : ∃ y, ys = [y] ∧ FullyRefines {} x y := by
  obtain ⟨y,tail,rfl,child,more⟩ := proof.split
  have emp : tail = [] := List.length_eq_zero_iff.mp more.1.symm
  subst tail
  exact ⟨_,rfl,child⟩

theorem Kids.mark (proof : Kids (.terminal [t] :: xs) ys) :
    ∃ tail, ys = .terminal [t] :: tail ∧ Kids xs tail := by
  obtain ⟨_,tail,rfl,⟨h,_⟩,more⟩ := proof.split
  cases h
  exact ⟨_,rfl,more⟩

abbrev forward : List Argument := [.pass .Yield,.pass .Await]

inductive PieceRow : Bool → List Atom → Prop
  | element : PieceRow false [.opt (.call .Elision []),.call .AssignmentExpression inArgs]
  | spread : PieceRow false [.opt (.call .Elision []),.call .SpreadElement forward]
  | property : PieceRow true [.call .PropertyDefinition forward]

inductive Row (obj : Bool) : List Atom → Prop
  | single (piece : PieceRow obj body) : Row obj body
  | more (piece : PieceRow obj body) : Row obj (.call (list obj) forward :: .word [44] :: body)

theorem row (mem : r ∈ productions {} (list obj)) : Row obj r.rhs := by
  cases obj
  · change r ∈ rulesElementList at mem
    simp only [rulesElementList,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact .single .element
    · exact .single .spread
    · exact .more .element
    · exact .more .spread
  · change r ∈ rulesPropertyDefinitionList at mem
    simp only [rulesPropertyDefinitionList,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact .single .property
    · exact .more .property

def Observed (exactTree : Bool) (env : Env) (xs ys : List Node) :=
  exactTree = true → env = clear ∧ Kids xs ys

private theorem itemCall (d : Derivation {} (productions {}) env [.call (entry obj) args] src rest)
    (ok : Observed exactTree env d.forest ys)
    (eq : bindArgs {} clear args = environment obj) : Candidate obj exactTree src rest ys := by
  cases d with
  | call mem enabled sub check next =>
    cases next
    by_cases yes : exactTree = true
    · obtain ⟨rfl,proof⟩ := ok yes
      obtain ⟨z,shape,ref⟩ := proof.single
      exact .inr ⟨_,_,_,z,rfl,⟨_,mem,enabled,check,sub,rfl⟩,fun _ => ⟨eq,shape,ref⟩⟩
    · exact .inr ⟨_,_,_,.terminal [],rfl,⟨_,mem,enabled,check,sub,rfl⟩,fun h => (yes h).elim⟩

theorem elision_start (d : Derivation {} (productions {}) env
    (.call .Elision [] :: more) src rest)
    (eq : src = t :: tail) (ne : t.text.map Fin.val ≠ [44]) : False := by
  have first : ∀ {body ts final e}, Derivation {} (productions {}) e body ts final →
      ((∃ args more, body = .call .Elision args :: more) ∨ body = [.word [44]]) →
      ts = t :: tail → False := by
    intro body ts final e deriv
    induction deriv with
    | call mem _ _ _ _ ih _ =>
      rintro (⟨_,_,form⟩ | form) matchAt <;> cases form
      change _ ∈ rulesElision at mem
      simp only [rulesElision,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact ih (.inr rfl) matchAt
      · exact ih (.inl ⟨_,_,rfl⟩) matchAt
    | word spell _ _ =>
      rintro (⟨_,_,form⟩ | form) matchAt <;> cases form
      cases matchAt
      exact ne spell
    | _ => rintro (⟨_,_,form⟩ | form); all_goals cases form
  exact first d (.inl ⟨_,_,rfl⟩) eq

theorem elision (d : Derivation {} (productions {}) env
    (.call .Elision [] :: more) src rest) : ¬Begin src := by
  rintro ⟨t,tail,eq,ne,_⟩
  exact elision_start d eq ne

theorem candidate (p : PieceRow obj body)
    (d : Derivation {} (productions {}) env body src rest)
    (ok : Observed exactTree env d.forest ys) : Candidate obj exactTree src rest ys := by
  cases p with
  | property => exact itemCall d ok (by funext p;cases p <;> rfl)
  | element =>
    cases d with
    | take more => exact .inl (elision more)
    | skip more => exact itemCall more ok (by funext p;cases p <;> rfl)
  | spread =>
    cases d with
    | take more => exact .inl (elision more)
    | skip more =>
      left
      rintro ⟨t,tail,eq,_,no,_⟩
      cases more with
      | call mem _ sub _ next =>
        cases next
        have eq' := Prefix.opening (w := [46,46,46]) (nt := .SpreadElement)
          ⟨_,mem,by assumption,by assumption,sub,rfl⟩ eq rfl
        exact no eq'

private theorem separate (part : Stream) (prior : List Node)
    (ok : Observed exactTree env
      (.production (list obj) part (bindArgs {} env forward) prior :: .terminal [t] :: xs) ys) :
    ∃ prev later, Observed exactTree (bindArgs {} env forward) prior prev ∧
      Observed exactTree env xs later ∧
      (exactTree = true → ys = .production (list obj) part clear prev :: .terminal [t] :: later) := by
  cases exactTree with
  | false => exact ⟨[],[],by simp [Observed]⟩
  | true =>
    obtain ⟨rfl,kids⟩ := ok rfl
    obtain ⟨_,_,rfl,head,more⟩ := kids.split
    obtain ⟨_,rfl,tail⟩ := more.mark
    obtain ⟨out,rfl,before⟩ := kids_refine head (by cases obj <;> rfl)
    have eq : bindArgs {} clear forward = clear := by funext p;cases p <;> rfl
    exact ⟨_,_,fun _ => ⟨eq,before⟩,fun _ => ⟨rfl,tail⟩,by rw [eq];simp⟩

private theorem journey (d : Derivation {} (productions {}) env body src rest)
    (rowOK : Row obj body) (ok : Observed exactTree env d.forest ys) :
    ∃ out, Journey obj exactTree src src [] rest out ∧ (exactTree = true → ys = out) := by
  induction d generalizing ys with
  | @call nt r env args part mid body rest mem enabled sub check next ih _ =>
    cases rowOK with
    | single piece =>
      exact ⟨_,.last (candidate piece (.call mem enabled sub check next) ok),fun _ => rfl⟩
    | more piece =>
      cases next with
      | word comma after =>
        obtain ⟨prev,later,left,right,full⟩ := separate (obj := obj) part sub.forest ok
        obtain ⟨earlier,path,same⟩ := ih (row mem) left
        have last := candidate piece after right
        refine ⟨_,path.add comma last,?_⟩
        intro actual
        rw [full actual,same actual]
        simp [branch]
  | skip next _ =>
    cases rowOK with
    | single piece => exact ⟨_,.last (candidate piece (.skip next) ok),fun _ => rfl⟩
  | take next _ =>
    cases rowOK with
    | single piece => exact ⟨_,.last (candidate piece (.take next) ok),fun _ => rfl⟩
  | _ => cases rowOK with | single piece => cases piece

theorem Expected.atEnd (parts : Expected obj stop src) (ending : Closing obj stop)
    (license : Licensed {} (list obj) env part rest xs) (eq : part ++ rest = src) :
    Boundary obj stop rest := by
  obtain ⟨r,mem,_,_,d,rfl⟩ := license
  obtain ⟨_,path,_⟩ := journey (exactTree := false) (ys := []) d (row mem) (by simp [Observed])
  subst src
  exact parts.boundary ending path

theorem Expected.unique (parts : Expected obj stop (part ++ stop)) (ending : Closing obj stop) :
    Determined (list obj) clear part stop := by
  rintro _ _ _ _ ⟨_,a,_,_,first,rfl⟩ ⟨_,b,_,_,second,rfl⟩ left right
  obtain ⟨_,rfl,p⟩ := kids_refine left (by cases obj <;> rfl)
  obtain ⟨_,rfl,q⟩ := kids_refine right (by cases obj <;> rfl)
  obtain ⟨_,u,matchLeft⟩ := journey (exactTree := true) first (row a) (fun _ => ⟨rfl,p⟩)
  obtain ⟨_,v,matchRight⟩ := journey (exactTree := true) second (row b) (fun _ => ⟨rfl,q⟩)
  rw [matchLeft rfl,matchRight rfl,parts.same ending u v]

end Ecma262.Runtime.JSONAgreement.Series
