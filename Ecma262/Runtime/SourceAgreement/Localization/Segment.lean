module

public import Ecma262.Runtime.SourceAgreement.Localization.Items

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Spread
open Grammar Layouts Nesting Comma

/-- The final item of a binding or assignment pattern. An empty item
models trailing elisions. An earlier list, if present, is followed by
exactly one syntactic separator before the optional run of holes. -/
structure Segment (ts pre gaps atom : Stream) : Prop where
  commas : Holes.Only gaps
  head : atom = [] ∨ Holes.Nonempty atom
  inside : Hidden 1 atom
  form : (pre = [] ∧ ts = gaps ++ atom) ∨
    (Holes.Listed pre ∧ ∃ t, mark t = true ∧ ts = pre ++ t :: (gaps ++ atom))

def Regular (ts : Stream) :=
  ∃ pre gaps atom, Segment ts pre gaps atom ∧ atom ≠ [] ∧ withDots atom = false

private theorem cut (a : Holes.Only u) (b : Holes.Only v)
    (p : x = [] ∨ Holes.Nonempty x) (q : y = [] ∨ Holes.Nonempty y)
    (eq : u ++ x = v ++ y) : u = v ∧ x = y := by
  have one {xs ys left right extra : Stream}
      (all : Holes.Only right) (h : xs = [] ∨ Holes.Nonempty xs)
      (k : right = left ++ extra) (e : xs = extra ++ ys) : extra = [] := by
    cases extra with
    | nil => rfl
    | cons t us =>
      rcases h with rfl|ok
      · contradiction
      rw [k,Holes.Only,List.all_append] at all
      exact (ok.2 _ _ e (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).2).1).elim
  rcases List.append_eq_append_iff.mp eq with ⟨extra,k,e⟩|⟨extra,k,e⟩
  · obtain rfl := one b p k e
    simp at k e
    exact ⟨k.symm,e⟩
  · obtain rfl := one a q k e
    simp at k e
    exact ⟨k,e.symm⟩

theorem Segment.unique (a : Segment ts left gaps x) (b : Segment ts right holes y) :
    left = right ∧ gaps = holes ∧ x = y := by
  have first := Holes.leading a.commas a.inside
  have second := Holes.leading b.commas b.inside
  rcases a.form with ⟨rfl,k⟩|⟨p,_,u,k⟩ <;> rcases b.form with ⟨rfl,e⟩|⟨q,_,v,e⟩
  · exact ⟨rfl,cut a.commas b.commas a.head b.head (k.symm.trans e)⟩
  · rw [←k,e] at first
    exact (q.different v first).elim
  · rw [←e,k] at second
    exact (p.different u second).elim
  · obtain ⟨same,_,last⟩ := Holes.split p q u v first second (k.symm.trans e)
    exact ⟨same,cut a.commas b.commas a.head b.head last⟩

theorem Regular.excludes (h : Regular ts) (p : Segment ts pre holes atom)
    (end' : atom = [] ∨ withDots atom = true) : False := by
  obtain ⟨_,_,_,q,nonempty,no⟩ := h
  obtain ⟨_,_,rfl⟩ := q.unique p
  exact end'.elim nonempty (fun yes => Bool.noConfusion (no.symm.trans yes))

def Ordinary (nt : NT) :=
  Holes.Element nt ∧ starts nt = true

def Element (c : Config) (nt : NT) :=
  Ordinary nt ∨ ∃ base, rows c nt = Holes.entryRows base ∧ Ordinary base

def Final (ts : Stream) :=
  ∃ gap atom, ts = gap ++ atom ∧ Holes.Only gap ∧ Holes.Nonempty atom ∧
    Hidden 1 atom ∧ withDots atom = false

private theorem ordinary (ok : Ordinary nt) (syn : LexicalAudit.syntactic nt)
    (h : Licensed c nt env ts rest xs) :
    Holes.Nonempty ts ∧ Hidden 1 ts ∧ withDots ts = false := by
  refine ⟨Holes.nonempty syn h ok.1.1,(summary h syn).hidden ok.1.2,?_⟩
  cases ts with
  | nil => rfl
  | cons t ts =>
    exact Bool.eq_false_iff.mpr fun k => excluded h ok.2 (.inl (beq_iff_eq.mp k))

theorem final (ok : Element c nt) (syn : LexicalAudit.syntactic nt)
    (h : Licensed c nt env ts rest xs) : Final ts := by
  rcases ok with direct|⟨_,rules,k⟩
  · exact ⟨[],ts,rfl,rfl,ordinary direct syn h⟩
  obtain ⟨_,m,p⟩ := layout syn h
  rw [rules] at m
  simp only [Holes.entryRows,List.mem_cons,List.not_mem_nil,or_false] at m
  rw [←h.span]
  rcases m with rfl|rfl
  · cases p with
    | call s sub next =>
      cases next
      exact ⟨[],_,by simp [Node.span],rfl,ordinary k s sub⟩
  · cases p with
    | call _ left next =>
      cases next with
      | call s sub next =>
        cases next
        exact ⟨_,_,by simp [Node.span],(Holes.elision left).1,ordinary k s sub⟩

structure ListRule (c : Config) (nt : NT) : Prop where
  complete : free true nt = true
  balanced : delta nt = 0
  entries : ∃ item, rows c nt = Holes.listRows nt item ∧ Element c item

theorem regular (ok : ListRule c nt) (syn : LexicalAudit.syntactic nt)
    (h : Licensed c nt env ts rest xs) : Regular ts := by
  obtain ⟨item,rowsEq,itemOk⟩ := ok.entries
  obtain ⟨_,m,p⟩ := layout syn h
  rw [rowsEq] at m
  simp only [Holes.listRows,List.mem_cons,List.not_mem_nil,or_false] at m
  rw [←h.span]
  rcases m with rfl|rfl
  · cases p with
    | call s sub next =>
      cases next
      obtain ⟨_,_,eq,all,ne,hidden,no⟩ := final itemOk s sub
      exact ⟨[],_,_,⟨all,.inr ne,hidden,.inl ⟨rfl,by simpa [Node.span] using eq⟩⟩,ne.1,no⟩
  · cases p with
    | call s left next =>
      obtain ⟨t,_,rfl,e,tail⟩ := Holes.stripWord next
      cases tail with
      | call u right more =>
        cases more
        obtain ⟨_,_,eq,all,ne,hidden,no⟩ := final itemOk u right
        have listed := Holes.listed s left ok.complete ok.balanced
        exact ⟨_,_,_,⟨all,.inr ne,hidden,.inr ⟨listed,t,beq_iff_eq.mpr e,
          by simp [Node.span,eq]⟩⟩,ne.1,no⟩

end Ecma262.Runtime.SourceAgreement.Localization.Spread
