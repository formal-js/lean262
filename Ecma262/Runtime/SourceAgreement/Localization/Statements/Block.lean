module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Clauses

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
open Grammar Layouts

def seq (length : Nat) := if length = 0 then [] else [many]
def widths (length : Nat) := if length = 0 then [] else [length]

theorem optional (h : Fits c env row xs) (opt : row = [] ∨ row = [many])
    (n : Nat) (m : Marks) (empty : m.firstCase = none) :
    let ts := xs.flatMap Node.span
    row = seq ts.length ∧ xs.map width = widths ts.length ∧
    ∃ r, scan (init n m) ts = init (n + ts.length) r ∧ r.lastDefault = m.lastDefault ∧
      r.firstCase.getD (n + ts.length) = n := by
  rcases opt with rfl|rfl
  · cases h
    exact ⟨rfl,rfl,m,rfl,rfl,by rw [empty];rfl⟩
  · unfold many at h
    cases h with
    | call _ lic tail =>
      cases tail
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      obtain ⟨_,walk,_,_⟩ := clauses lic n m
      have ne := Nat.ne_of_gt (positive lic rfl)
      refine ⟨by rw [seq,ite_eq_right ne],by rw [widths,ite_eq_right ne];rfl,_,walk,rfl,?_⟩
      simp [result,empty]

def blockData (len : Nat) (m : Marks) : List Atom × List Nat :=
  match m.lastDefault with
  | none => (seq len,widths len)
  | some n =>
    let base := m.firstCase.getD len
    (seq n ++ other :: seq (len-base),widths n ++ (base-n) :: widths (len-base))

def decode (ts : Stream) := blockData ts.length (scan (init 0 {}) ts).marks

theorem standard (h : Fits c env row xs) (opt : row = [] ∨ row = [many]) :
    (row,xs.map width) = decode (xs.flatMap Node.span) := by
  obtain ⟨a,b,r,walk,ld,_⟩ := optional h opt 0 {} rfl
  rw [decode,walk,init,blockData]
  change r.lastDefault = none at ld
  simp only [ld,a,b]

theorem extra (p : Fits c env before xs) (pre : before = [] ∨ before = [many])
    (q : Fits c env (other :: after) ys) (post : after = [] ∨ after = [many]) :
    (before ++ other :: after,(xs ++ ys).map width) = decode ((xs ++ ys).flatMap Node.span) := by
  obtain ⟨a,b,r,walk,_,_⟩ := optional p pre 0 {} rfl
  rw [Nat.zero_add] at walk
  unfold other at q
  cases q with
  | @call _ _ mid _ _ _ _ _ lic tail =>
    let start := (xs.flatMap Node.span).length
    obtain ⟨d,e,last,steps,ld,fc⟩ := optional tail post (start+mid.length) (marked r start true) rfl
    change last.lastDefault = some start at ld
    simp only [List.map_append,List.map_cons,List.flatMap_append,List.flatMap_cons,Node.span,
      decode,append,walk,clause (d := true) lic,List.length_append]
    rw [steps,← Nat.add_assoc,blockData]
    unfold start at ld fc
    simp only [init,ld,fc,start,Nat.add_sub_cancel_left]
    rw [a,b,d,e]
    rfl

def bodies := [[],[many],[other],[other,many],[many,other],[many,other,many]]

theorem inside (h : Fits c env row xs) (m : row ∈ bodies) :
    (row,xs.map width) = decode (xs.flatMap Node.span) := by
  simp only [bodies,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact standard h (.inl rfl)
  · exact standard h (.inr rfl)
  · exact extra .done (.inl rfl) h (.inl rfl)
  · exact extra .done (.inl rfl) h (.inr rfl)
  · unfold many at h
    cases h with
    | call syn lic tail => exact extra (.call syn lic .done) (.inr rfl) tail (.inl rfl)
  · unfold many at h
    cases h with
    | call syn lic tail => exact extra (.call syn lic .done) (.inr rfl) tail (.inr rfl)

theorem part (p : Licensed c .CaseBlock env ts rest xs) :
    ∃ first last body, ts = first :: (body ++ [last]) ∧
      xs.map tag = (Holes.Framed [123] [125] (decode body).1).map (symbol c env) ∧
      xs.map width = 1 :: ((decode body).2 ++ [1]) := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ bodies.map (Holes.Framed [123] [125]) at m
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,_,eq,w,f⟩ := Holes.trim h
  exact ⟨_,_,_,p.span.symm.trans eq,by rw [←inside f mem];exact h.tags,
    by rw [←inside f mem];exact w⟩

theorem caseBlock : Stable .CaseBlock := by
  intro _ _ _ _ _ _ p q
  obtain ⟨_,_,_,rfl,a,b⟩ := part p
  obtain ⟨_,_,_,eq,u,v⟩ := part q
  obtain rfl := Holes.sameInside eq
  exact ⟨a.trans u.symm,b.trans v.symm⟩

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
