module

public import Ecma262.Runtime.SourceAgreement.Localization.Branches

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Lexical
open Grammar

abbrev clear : Env := fun _ => false
abbrev node (nt : NT) (ts : Stream) (xs : List Node) := Node.production nt ts clear xs
abbrev one (p : CodePoint) := input [p]

def Matched (c : Config) (env : Env) (body : List Atom) (ts : Stream) (xs : List Node) :=
  ∃ rest, ∃ d : Derivation c (productions c) env body (ts ++ rest) rest, d.forest = xs

def Piece (c : Config) (nt : NT) (ts : Stream) (xs : List Node) :=
  ∃ rest, Licensed c nt clear ts rest xs

def Unique (c : Config) (nt : NT) :=
  ∀ {ts xs ys}, Piece c nt ts xs → Piece c nt ts ys → xs = ys

def Code (c : Config) (nt : NT) :=
  ∀ {a b xs ys s t}, Piece c nt a xs → Piece c nt b ys →
    a ++ s = b ++ t → a = b ∧ xs = ys

theorem Code.unique (h : Code c nt) : Unique c nt := fun a b => (h (s := []) (t := []) a b rfl).2

theorem Matched.span (h : Matched c env body ts xs) : xs.flatMap Node.span = ts := by
  obtain ⟨_,d,rfl⟩ := h
  exact List.append_cancel_right d.forest_span

theorem Piece.span (h : Piece c nt ts xs) : xs.flatMap Node.span = ts := by
  obtain ⟨_,h⟩ := h
  exact h.span

theorem Piece.row (h : Piece c nt ts xs) :
    ∃ r ∈ productions c nt, (∀ p b, (p,b) ∈ r.conditions → clear p = b) ∧
       Matched c clear r.rhs ts xs := by
  obtain ⟨rest,r,m,e,_,d,h⟩ := h
  exact ⟨r,m,e,rest,d,h⟩

private theorem strip (h : Matched c env body ts xs) :
    ∃ rest input', ts ++ rest = input' ∧
      ∃ d : Derivation c (productions c) env body input' rest, d.forest = xs := by
  obtain ⟨_,d,h⟩ := h
  exact ⟨_,_,rfl,d,h⟩

theorem Matched.empty (h : Matched c env [] ts xs) : ts = [] ∧ xs = [] := by
  obtain ⟨_,_,eq,d,rfl⟩ := strip h
  cases d
  exact ⟨List.append_cancel_right eq,rfl⟩

theorem Matched.chars (h : Matched c env (.chars text :: body) ts xs) :
    ∃ ps tail ys, ps.map Fin.val = text ∧ ts = input ps ++ tail ∧
      xs = .terminal (input ps) :: ys ∧ Matched c env body tail ys := by
  obtain ⟨_,_,eq,d,rfl⟩ := strip h
  cases d with
  | chars ok next =>
    obtain ⟨part,k⟩ := next.suffix
    rw [k,←List.append_assoc] at eq
    refine ⟨_,part,_,ok,List.append_cancel_right eq,rfl,?_⟩
    generalize hk : next.forest = ys
    cases k
    exact ⟨_,next,hk⟩

theorem Matched.point (p : CodePoint) (h : Matched c env (.chars [p.val] :: body) ts xs) :
    ∃ tail ys, ts = one p ++ tail ∧ xs = .terminal (one p) :: ys ∧ Matched c env body tail ys := by
  obtain ⟨ps,tail,ys,h,eq,k,done⟩ := h.chars
  rcases ps with _|⟨q,_|⟨r,rs⟩⟩ <;> simp at h
  have same : q = p := Fin.ext h
  subst q
  exact ⟨_,_,eq,k,done⟩

theorem Matched.call (h : Matched c clear (.call nt args :: body) ts xs)
    (off : bindArgs c clear args = clear := by rfl) :
    ∃ first tail sub ys, ts = first ++ tail ∧ xs = node nt first sub :: ys ∧
      Piece c nt first sub ∧ Matched c clear body tail ys := by
  obtain ⟨_,_,eq,d,rfl⟩ := strip h
  cases d with
  | @call _ _ _ _ first _ _ _ mem enabled sub check next =>
    obtain ⟨part,k⟩ := next.suffix
    rw [k,←List.append_assoc] at eq
    have piece : Piece c nt first sub.forest := by
      generalize hs : sub.forest = below
      unfold Piece
      rw [←off]
      exact ⟨_,_,mem,enabled,check,sub,hs⟩
    refine ⟨first,part,_,next.forest,List.append_cancel_right eq,?_,piece,?_⟩
    · simp only [Derivation.forest,off,node]
    · generalize hk : next.forest = ys
      cases k
      exact ⟨_,next,hk⟩

theorem Matched.only (h : Matched c clear [.call nt args] ts xs)
    (off : bindArgs c clear args = clear := by rfl) :
    ∃ sub, xs = [node nt ts sub] ∧ Piece c nt ts sub := by
  obtain ⟨part,rest,sub,ys,rfl,rfl,p,q⟩ := h.call off
  obtain ⟨rfl,rfl⟩ := q.empty
  rw [List.append_nil]
  exact ⟨_,rfl,p⟩

theorem Matched.literal (h : Matched c clear [.chars text] ts xs) :
    xs = [.terminal ts] ∧ spelling ts = text := by
  obtain ⟨ps,_,_,eq,rfl,rfl,last⟩ := h.chars
  obtain ⟨rfl,rfl⟩ := last.empty
  simp only [List.append_nil,Notation.spelling_input,eq,and_self]

theorem Unique.noFork (same : Unique c nt) (ts : Stream) : ¬Fork c nt [] ts := by
  have view {tokens} (p : Parse c nt [] tokens) :
      ∃ xs, Piece c nt tokens xs ∧ root p = node nt tokens xs := by
    cases p with
    | call mem enabled sub check done =>
      cases done
      refine ⟨sub.forest,?_,rfl⟩
      simpa only [List.append_nil] using
        (show Piece c nt _ sub.forest from ⟨_,_,mem,enabled,check,sub,rfl⟩)
  rintro ⟨p,q,ne⟩
  obtain ⟨_,a,h⟩ := view p
  obtain ⟨_,b,k⟩ := view q
  exact ne (by rw [h,k,same a b])

end Ecma262.Runtime.SourceAgreement.Localization.Lexical
