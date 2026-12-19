module

public import Ecma262.Runtime.SourceAgreement.Localization.Regexp
public import Ecma262.Grammar.StringNumeric.Digits

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Numerals
open Grammar Lexical
open Grammar.StringNumeric (tokens point Base charRule)

def sep : Env := fun p => decide (p = .Sep)
def make (nt : NT) (env : Env) (ds : List Nat) (xs : List Node) :=
  Node.production nt (tokens ds) env xs
def literal (ds : List Nat) := Node.terminal (tokens ds)

theorem spelling (ps : Source) : tokens (ps.map Fin.val) = input ps := Ecma262.Grammar.JSONScript.Numeric.tokens_input ps

def Body (c : Config) (env : Env) (body : List Atom) (ds : List Nat) (xs : List Node) :=
  ∃ ps : Source, ps.map Fin.val = ds ∧ Matched c env body (input ps) xs

def Read (c : Config) (nt : NT) (env : Env) (ds : List Nat) (xs : List Node) :=
  ∃ ps : Source, ps.map Fin.val = ds ∧ ∃ rest, Licensed c nt env (input ps) rest xs

def Deterministic (c : Config) (nt : NT) (env : Env) :=
  ∀ {ds xs ys}, Read c nt env ds xs → Read c nt env ds ys → xs = ys

theorem Read.row (h : Read c nt env ds xs) :
    ∃ r ∈ productions c nt, Body c env r.rhs ds xs := by
  obtain ⟨ps,eq,rest,r,m,_,_,d,k⟩ := h
  exact ⟨_,m,ps,eq,rest,d,k⟩

theorem Body.done (h : Body c env [] ds xs) : ds = [] ∧ xs = [] := by
  obtain ⟨ps,rfl,matched⟩ := h
  obtain ⟨empty,rfl⟩ := matched.empty
  simp [input] at empty
  subst ps
  exact ⟨rfl,rfl⟩

theorem Body.opt (h : Body c env (.opt a :: body) ds xs) :
    Body c env body ds xs ∨ Body c env (a :: body) ds xs := by
  obtain ⟨ps,rfl,rest,d,rfl⟩ := h
  cases d with
  | skip next => exact .inl ⟨_,rfl,_,next,rfl⟩
  | take next => exact .inr ⟨_,rfl,_,next,rfl⟩

theorem Body.chars (h : Body c env (.chars text :: body) ds xs) :
    ∃ tail ys, ds = text ++ tail ∧ xs = literal text :: ys ∧ Body c env body tail ys := by
  obtain ⟨ps,rfl,p⟩ := h
  obtain ⟨left,ts,ys,rfl,eq,rfl,more⟩ := p.chars
  obtain ⟨l,r,rfl,eq₁,eq₂⟩ := List.map_eq_append_iff.mp eq
  have leq : l = left := (List.map_inj_right (fun _ _ h => (List.cons.inj (Token.mk.inj h).1).1)).mp eq₁
  subst l ts
  exact ⟨_,_,List.map_append,by rw [literal,spelling],r,rfl,more⟩

theorem Body.bare (h : Body c env [.chars text] ds xs) :
    ds = text ∧ xs = [literal text] := by
  obtain ⟨_,_,rfl,rfl,k⟩ := h.chars
  obtain ⟨rfl,rfl⟩ := k.done
  exact ⟨List.append_nil _,rfl⟩

private theorem callAux (h : Matched c env (.call nt args :: body) ts xs) :
    ∃ first last sub ys, ts = first ++ last ∧
      xs = .production nt first (bindArgs c env args) sub :: ys ∧
      (∃ rest, Licensed c nt (bindArgs c env args) first rest sub) ∧ Matched c env body last ys := by
  obtain ⟨suffix,d,h⟩ := h
  generalize eq : ts ++ suffix = origin at d
  cases d with
  | call m en sub check next =>
    obtain ⟨part,hp⟩ := next.suffix
    rw [hp,←List.append_assoc] at eq
    refine ⟨_,part,_,next.forest,List.append_cancel_right eq,h.symm,⟨_,_,m,en,check,sub,rfl⟩,?_⟩
    generalize hk : next.forest = ys
    cases hp
    exact ⟨_,next,hk⟩

theorem Body.call (h : Body c env (.call nt args :: body) ds xs)
    (param : bindArgs c env args = ρ) :
    ∃ a b sub ys, ds = a ++ b ∧ xs = make nt ρ a sub :: ys ∧
      Read c nt ρ a sub ∧ Body c env body b ys := by
  obtain ⟨ps,rfl,h⟩ := h
  obtain ⟨first,last,sub,ys,eq,rfl,read,tail⟩ := callAux h
  obtain ⟨l,r,rfl,eq₁,eq₂⟩ := List.map_eq_append_iff.mp eq
  subst first last
  exact ⟨_,_,sub,ys,List.map_append,by rw [make,spelling,param];rfl,⟨l,rfl,param ▸ read⟩,r,rfl,tail⟩

theorem Body.only (h : Body c env [.call nt args] ds xs)
    (param : bindArgs c env args = ρ) :
    ∃ sub, xs = [make nt ρ ds sub] ∧ Read c nt ρ ds sub := by
  obtain ⟨_,_,_,_,rfl,rfl,k,t⟩ := h.call param
  obtain ⟨rfl,rfl⟩ := t.done
  rw [List.append_nil]
  exact ⟨_,rfl,k⟩

theorem noArgs (c : Config) (env : Env) : bindArgs c env [] = clear := rfl
theorem enabled (c : Config) (env : Env) : bindArgs c env [.on .Sep] = sep := by
  funext p;cases p <;> rfl
theorem passed (c : Config) : bindArgs c sep [.pass .Sep] = sep := by
  funext p;cases p <;> rfl

end Ecma262.Runtime.SourceAgreement.Localization.Numerals
