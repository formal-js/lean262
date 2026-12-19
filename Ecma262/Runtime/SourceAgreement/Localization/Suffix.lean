module

public import Ecma262.Runtime.SourceAgreement.Localization.Numeric

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals

/-- Unlike a bare span, the following input is essential in the string
grammar. For example the legality of a one-digit octal escape depends on
the next code point. Every child below receives that original suffix. -/
def Match (c : Config) (body : List Atom) (ds rest : List Nat) (xs : List Node) :=
  ∃ a b : Source, a.map Fin.val = ds ∧ b.map Fin.val = rest ∧
    ∃ d : Derivation c (productions c) clear body (input a ++ input b) (input b),
      d.forest = xs

def Hit (c : Config) (nt : NT) (ds rest : List Nat) (xs : List Node) :=
  ∃ a b : Source, a.map Fin.val = ds ∧ b.map Fin.val = rest ∧
    Licensed c nt clear (input a) (input b) xs

def Fixed (c : Config) (nt : NT) :=
  ∀ {ds rest xs ys}, Hit c nt ds rest xs → Hit c nt ds rest ys → xs = ys

def Predict (c : Config) (nt : NT) :=
  ∀ {ds es r s xs ys}, Hit c nt ds r xs → Hit c nt es s ys →
    ds ++ r = es ++ s → ds = es ∧ xs = ys

theorem Hit.row (h : Hit c nt ds rest xs) :
    ∃ r ∈ productions c nt, r.check.holds c ds ∧ Match c r.rhs ds rest xs := by
  obtain ⟨a,b,rfl,rfl,r,m,_,check,d,eq⟩ := h
  rw [Notation.spelling_input] at check
  exact ⟨_,m,check,_,_,rfl,rfl,d,eq⟩

theorem Hit.read (h : Hit c nt ds rest xs) : Read c nt clear ds xs := by
  obtain ⟨a,_,m,_,p⟩ := h
  exact ⟨a,m,_,p⟩

theorem Match.raw (h : Match c syms ds rest xs) : Body c clear syms ds xs := by
  obtain ⟨a,_,m,_,d,eq⟩ := h
  exact ⟨a,m,_,d,eq⟩

theorem Match.opt (h : Match c (.opt a :: body) ds rest xs) :
    Match c body ds rest xs ∨ Match c (a :: body) ds rest xs := by
  obtain ⟨a,b,rfl,rfl,d,rfl⟩ := h
  cases d with
  | skip next => exact .inl ⟨a,b,rfl,rfl,next,rfl⟩
  | take next => exact .inr ⟨a,b,rfl,rfl,next,rfl⟩

private theorem strip (h : Match c body ds rest xs) :
    ∃ (a b : Source) (src : Stream), a.map Fin.val = ds ∧ b.map Fin.val = rest ∧
      input a ++ input b = src ∧
      ∃ d : Derivation c (productions c) clear body src (input b), d.forest = xs := by
  obtain ⟨_,_,x,y,d,e⟩ := h
  exact ⟨_,_,_,x,y,rfl,d,e⟩

theorem Match.chars (h : Match c (.chars text :: body) ds rest xs) :
    ∃ tail ys, ds = text ++ tail ∧ xs = literal text :: ys ∧ Match c body tail rest ys := by
  obtain ⟨a,b,_,rfl,rfl,eq,d,rfl⟩ := strip h
  cases d with
  | @chars _ _ _ _ _ ps ok next =>
    subst text
    obtain ⟨part,k⟩ := next.suffix
    rw [k,←List.append_assoc] at eq
    obtain ⟨l,r,rfl,hex,e⟩ := List.map_eq_append_iff.mp (List.append_cancel_right eq)
    have leq : l = ps := (List.map_inj_right (fun _ _ h => (List.cons.inj (Token.mk.inj h).1).1)).mp hex
    subst l part
    refine ⟨_,next.forest,List.map_append,by rw [literal,Numerals.spelling];rfl,r,b,rfl,rfl,?_⟩
    generalize hk : next.forest = ys
    cases k
    exact ⟨next,hk⟩

theorem Match.call (h : Match c (.call nt [] :: body) ds rest xs) :
    ∃ a b sub ys, ds = a ++ b ∧ xs = make nt clear a sub :: ys ∧
      Hit c nt a (b ++ rest) sub ∧ Match c body b rest ys := by
  obtain ⟨a,b,_,rfl,rfl,eq,d,rfl⟩ := strip h
  cases d with
  | @call _ _ _ _ first ts _ _ m en sub check next =>
    obtain ⟨part,k⟩ := next.suffix
    rw [k,←List.append_assoc] at eq
    obtain ⟨l,r,rfl,e,g⟩ := List.map_eq_append_iff.mp (List.append_cancel_right eq)
    subst first part
    refine ⟨_,_,sub.forest,next.forest,List.map_append,?_,⟨l,r ++ b,rfl,List.map_append,?_⟩,
      r,b,rfl,rfl,?_⟩
    · rw [make,Numerals.spelling];rfl
    · have valid : Licensed c nt clear (input l) ts sub.forest :=
        ⟨_,m,en,check,sub,rfl⟩
      rw [show input (r ++ b) = input r ++ input b from List.map_append]
      exact k ▸ valid
    · generalize hk : next.forest = ys
      cases k
      exact ⟨next,hk⟩

theorem Match.only (h : Match c [.call nt []] ds rest xs) :
    ∃ sub, xs = [make nt clear ds sub] ∧ Hit c nt ds rest sub := by
  obtain ⟨_,_,_,_,rfl,rfl,p,t⟩ := h.call
  obtain ⟨rfl,rfl⟩ := t.raw.done
  rw [List.append_nil]
  exact ⟨_,rfl,p⟩

def nextIs (codes : List (List Nat)) : List Nat → Bool
  | [] => false
  | d :: _ => codes.contains [d]

theorem Match.look (h : Match c (.look positive [[.word codes]] :: body) ds rest xs) :
    nextIs codes (ds ++ rest) = positive ∧ Match c body ds rest xs := by
  obtain ⟨a,b,rfl,rfl,d,rfl⟩ := h
  cases d with
  | look eq next =>
    refine ⟨?_,a,b,rfl,rfl,next,rfl⟩
    cases a with
    | nil => cases b <;> simpa [input,ahead,nextIs] using eq
    | cons => simpa [input,ahead,nextIs] using eq

theorem Match.finalLook (h : Match c [.look positive [[.word codes]]] ds rest xs) :
    ds = [] ∧ xs = [] ∧ nextIs codes rest = positive := by
  obtain ⟨ok,tail⟩ := h.look
  obtain ⟨rfl,rfl⟩ := tail.raw.done
  exact ⟨rfl,rfl,ok⟩

theorem Match.glyph (table : Glyph c nt codes) (h : Match c (.call nt [] :: body) ds rest xs) :
    ∃ d ∈ codes, ∃ tail ys, ds = d :: tail ∧ xs = unit nt d :: ys ∧ Match c body tail rest ys := by
  obtain ⟨_,_,_,_,rfl,rfl,read,last⟩ := h.call
  obtain ⟨d,m,rfl,rfl⟩ := Numerals.glyph table read.read
  exact ⟨d,m,_,_,rfl,rfl,last⟩

theorem Fixed.noFork (fixed : Fixed c nt) (ps : Source) : ¬Fork c nt [] (input ps) := by
  have tree (p : Parse c nt [] (input ps)) :
      ∃ xs, Hit c nt (ps.map Fin.val) [] xs ∧ root p = make nt clear (ps.map Fin.val) xs := by
    have body : Match c [.call nt []] (ps.map Fin.val) [] p.forest :=
      ⟨ps,[],rfl,rfl,by change ∃ d : Parse c nt [] (input ps ++ []), d.forest = p.forest;rw [List.append_nil];exact ⟨p,rfl⟩⟩
    obtain ⟨xs,eq,valid⟩ := body.only
    have singleton {ts} (d : Parse c nt [] ts) : d.forest = [root d] := by
      cases d with
      | call _ _ _ _ done => cases done;simp [Derivation.forest,root]
    rw [singleton p] at eq
    exact ⟨_,valid,(List.cons.inj eq).1⟩
  rintro ⟨p,q,ne⟩
  obtain ⟨_,a,x⟩ := tree p
  obtain ⟨_,b,y⟩ := tree q
  exact ne (by rw [x,y,fixed a b])

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
