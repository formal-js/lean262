module

public import Ecma262.Runtime.SourceAgreement.Localization.Depth

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Nesting
open Grammar Layouts

/-- No operator of the nominated rank occurs at depth zero. -/
def Hidden (rank : Int) (ts : Stream) :=
  ∀ left t right, ts = left ++ t :: right → depth left = 0 → (stamp t).2 ≠ rank

theorem Summary.hidden (s : Summary low final ts) (h : rank < low) : Hidden rank ts := by
  intro left t right eq zero
  have bound := s.lower left t right eq
  rw [zero] at bound
  omega

/-- The selected marker is the first or the last of its rank at
depth zero, depending on which side is known to hide such markers. -/
structure Marker (last : Bool) (rank : Int) (a : Stream) (t : Token) (b : Stream) : Prop where
  before : depth a = 0
  change : (stamp t).1 = 0
  level : (stamp t).2 = rank
  side : Hidden rank (if last then b else a)

theorem Marker.proper (p : Marker last rank a t b) (q : Marker last rank x u y)
    (left : x = a ++ extra) (right : t :: b = extra ++ u :: y) : extra = [] := by
  cases extra with
  | nil => rfl
  | cons v rest =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj right
    cases last with
    | false =>
      exact (q.side a t rest left p.before p.level).elim
    | true =>
      have zero := q.before
      rw [left,add,p.before,cons,p.change] at zero
      exact (p.side rest u y rfl (by omega) q.level).elim

theorem Marker.same (p : Marker last rank a t b) (q : Marker last rank x u y)
    (eq : a ++ t :: b = x ++ u :: y) : a = x ∧ t = u ∧ b = y := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,l,r⟩ | ⟨extra,l,r⟩
  · have empty := p.proper q l r
    subst extra
    simp at l r;exact ⟨l.symm,r⟩
  · have empty := q.proper p l r
    subst extra
    simp at l r;exact ⟨l,r.1.symm,r.2.symm⟩

def allowed (last : Bool) (rank : Int) : List Atom → Bool
  | [.call child _] => decide (rank < threshold child)
  | [.call first _,.word op,.call second _] =>
    delta first == 0 && physical op == (0,rank) &&
    decide (rank < threshold (if last then second else first))
  | _ => false

def key : List Atom → Option (List Nat)
  | [.call _ _,.word op,.call _ _] => some op
  | _ => none

def separated (rank : Int) (ls : List (List Atom)) :=
  decide (ls.map key).Nodup && (ls.all (allowed true rank) || ls.all (allowed false rank))

private theorem distinct {ls : List (List Atom)} (no : (ls.map key).Nodup) (l : x ∈ ls) (r : y ∈ ls)
    (eq : key x = key y) : x = y := by
  induction ls with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨h,k⟩ := List.nodup_cons.mp no
    rcases List.mem_cons.mp l with rfl|m <;> rcases List.mem_cons.mp r with rfl|n
    · rfl
    · exact (h (List.mem_map.mpr ⟨_,n,eq.symm⟩)).elim
    · exact (h (List.mem_map.mpr ⟨_,m,eq⟩)).elim
    · exact ih k m n

inductive Position (last : Bool) (rank : Int) (slots : List Atom) (xs : List Node) : Prop
  | base (none : key slots = Option.none) (hide : Hidden rank (xs.flatMap Node.span))
      (lengths : xs.map width = [(xs.flatMap Node.span).length])
  | binary {a t b} (mark : Marker last rank a t b)
      (some : key slots = Option.some (t.text.map Fin.val))
      (stream : xs.flatMap Node.span = a ++ t :: b)
      (lengths : xs.map width = [a.length,1,b.length])

private theorem locate (f : Fits c env slots xs) (yes : allowed last rank slots = true) :
    Position last rank slots xs := by
  unfold allowed at yes
  split at yes
  · cases f with
    | call syn lic next =>
      cases next
      apply Position.base rfl
      · simpa only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] using
          (summary lic syn).hidden (of_decide_eq_true yes)
      · simp [width,Node.span]
  · cases f with
    | @call _ _ a _ _ _ _ syn p next =>
      cases next with
      | word t next =>
        cases next with
        | @call _ _ b _ _ _ _ other q next =>
          cases next
          obtain ⟨⟨left,word⟩,higher⟩ := by simpa using yes
          have mark : stamp t = (0,rank) := word
          refine Position.binary (a := a) (t := t) (b := b)
            ⟨(summary p syn).balance.trans left,by rw [mark],by rw [mark],?_⟩ rfl ?_ ?_
          · cases last
            · exact (summary p syn).hidden higher
            · exact (summary q other).hidden higher
          · simp [Node.span]
          · rfl
  · contradiction



theorem Position.same (p : Position last rank x xs) (q : Position last rank y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) :
    key x = key y ∧ xs.map width = ys.map width := by
  cases p with
  | base a no first =>
    cases q with
    | base b _ second => rw [a,b,first,second,eq];simp
    | binary mark _ stream _ => exact (no _ _ _ (eq.trans stream) mark.before mark.level).elim
  | binary mark k stream sizes =>
    cases q with
    | base _ no _ => exact (no _ _ _ (eq.symm.trans stream) mark.before mark.level).elim
    | binary other m tokens widths =>
      obtain ⟨rfl,rfl,rfl⟩ := mark.same other (stream.symm.trans (eq.trans tokens))
      exact ⟨k.trans m.symm,sizes.trans widths.symm⟩

theorem layout_unique (yes : separated rank ls = true)
    (l : x ∈ ls) (r : y ∈ ls) (p : Fits c env x xs) (q : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : x = y ∧ xs.map width = ys.map width := by
  obtain ⟨no,which⟩ := Bool.and_eq_true_iff.mp yes
  have aux {last} (ok : ls.all (allowed last rank) = true) :
      x = y ∧ xs.map width = ys.map width := by
    have a := locate p (List.all_eq_true.mp ok _ l)
    have b := locate q (List.all_eq_true.mp ok _ r)
    obtain ⟨same,widths⟩ := a.same b eq
    exact ⟨distinct (of_decide_eq_true no) l r same,widths⟩
  exact (Bool.or_eq_true_iff.mp which).elim aux aux

theorem unique (yes : separated (threshold nt) (rows c nt) = true)
    (syn : LexicalAudit.syntactic nt = true)
    (p : Licensed c nt env ts s xs) (q : Licensed c nt env ts t ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width := by
  obtain ⟨_,l,a⟩ := layout syn p
  obtain ⟨_,r,b⟩ := layout syn q
  obtain ⟨rfl,h⟩ := layout_unique yes l r a b (p.span.trans q.span.symm)
  exact ⟨a.tags.trans b.tags.symm,h⟩

def remaining (c : Config) (n : Nat) :=
  (possibleSites c n).filter fun nt => !separated (threshold nt) (rows c nt)

/-- A genuine conflict in the earlier list of sites cannot occur at
a checked separator production. -/
def Unresolved (c : Config) (n : Nat) (w : Stream) :=
  ∃ nt ∈ remaining c n, ∃ env ts rest xs ys,
    Interval w (ts ++ rest) ∧
    Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧
    ∃ x ∈ rows c nt, ∃ y ∈ rows c nt,
      Fits c env x xs ∧ Fits c env y ys ∧
      ((x ≠ y ∧ conflict c n x y = true) ∨
        (x = y ∧ anchored c x = false ∧ xs.map width ≠ ys.map width))

theorem unresolved (h : Site c n w) : Unresolved c n w := by
  obtain ⟨nt,mem,_,_,_,_,_,region,p,q,x,l,y,r,a,b,bad⟩ := h
  have no : separated (threshold nt) (rows c nt) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨same,widths⟩ := layout_unique yes l r a b (p.span.trans q.span.symm)
    exact bad.elim (fun h => h.1 same) (fun h => h.2.2 widths)
  exact ⟨nt,List.mem_filter.mpr ⟨mem,by simp [no]⟩,_,_,_,_,_,region,p,q,x,l,y,r,a,b,bad⟩

open SourceCode SourceRejection

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n, Unresolved (entry.config f) n tokens := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Layouts.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n => unresolved (bad n)⟩

end Ecma262.Runtime.SourceAgreement.Localization.Nesting
