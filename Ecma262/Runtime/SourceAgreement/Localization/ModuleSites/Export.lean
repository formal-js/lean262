module

public import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Starts

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ModuleSites
open Grammar Layouts Nesting Sections Residual

private def reexport := [Atom.call .ExportFromClause [],.call .FromClause []]
private def attrib := reexport ++ [.call .WithClause []]
private def names := [Atom.call .NamedExports []]
private def clauses := [reexport,attrib,names]
private def direct := clauses.map fun row => Atom.word exportWord :: (row ++ [.word [59]])
private def other (c : Config) := (rows c .ExportDeclaration).drop 3

private theorem splitRows (c : Config) : rows c .ExportDeclaration = direct ++ other c := rfl

set_option smartUnfolding false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem separate (c : Config) :
    direct.all (fun a => (other c).all fun b => !Comma.crosses c 2 4 a b) = true := by rfl

private theorem choose (c : Config) : Comma.choice c 2 4 (other c) = false := by rfl

private theorem fixedOther (c : Config) : (other c).all (Enclosure.determined c 2) := by rfl

private theorem incompatible (l : x ∈ direct) (r : y ∈ other c)
    (a : Fits c env x xs) (ax : Supplied c xs rest) (b : Fits c env y ys)
    (bx : Supplied c ys rest) (eq : xs.flatMap Node.span = ys.flatMap Node.span) : False := by
  have yes : Comma.crosses c 2 4 x y = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨conflict_of 2 a b eq,Categories.compatible a ax b bx eq 4⟩,
      Comma.edge_agree a b eq true⟩,Comma.edge_agree a b eq false⟩
  have no := List.all_eq_true.mp (List.all_eq_true.mp (separate c) _ l) _ r
  rw [yes] at no
  contradiction

private def code (size : Nat) (t : Token) (body : Stream) : List Atom × List Nat :=
  if t.text.map Fin.val = withWord then (attrib,[size - body.length - 3,2,body.length+1])
  else (reexport,[size-2,2])

/-- Named exports are one intact braced group. In the other cases the
last intact group recovers both the optional attributes and their width. -/
private def Shape (ts : Stream) (row : List Atom) (ws : List Nat) :=
  (Enclosure.Whole ts ∧ depth ts = 0 ∧ (row,ws) = (names,[ts.length])) ∨
    ∃ t body, EndPart ts t body ∧ (row,ws) = code ts.length t body

private theorem decodeClause (a : Fits c env row xs) (m : row ∈ clauses) :
    Shape (xs.flatMap Node.span) row (xs.map width) := by
  simp only [clauses,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · unfold reexport at a
    cases a with
    | @call _ _ pre _ _ _ _ _ _ more =>
      cases more with
      | call _ lic tail =>
        cases tail
        obtain ⟨t,u,rfl,e,i,k⟩ := fromPart lic
        have ne : fromWord ≠ withWord := by decide
        refine .inr ⟨t,[u],⟨pre,by simp [Node.span],i,k⟩,?_⟩
        simp [code,e,ne,width,Node.span]
  · change Fits _ _ [.call .ExportFromClause [],.call .FromClause [],.call .WithClause []] _ at a
    cases a with
    | @call _ _ pre _ _ _ _ _ _ more =>
      cases more with
      | call _ lic next =>
        obtain ⟨f,u,rfl,_,_,_⟩ := fromPart lic
        cases next with
        | call _ w tail =>
          cases tail
          obtain ⟨t,b,rfl,e,i,k⟩ := withPart w
          refine .inr ⟨t,b,⟨pre ++ [f,u],by simp [Node.span],i,k⟩,?_⟩
          simp [code,e,width,Node.span]
          omega
  · unfold names at a
    cases a with
    | call _ lic more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact .inl ⟨Enclosure.intact lic rfl (n := 0) rfl,(summary lic rfl).balance,rfl⟩

private theorem indivisible (h : Enclosure.Whole ts) (k : depth ts = 0)
    (endPart : EndPart ts t body) : False := by
  obtain ⟨pre,rfl,i,d⟩ := endPart
  rw [Nesting.add,d,Int.add_zero] at k
  exact i.present (h.proper (pre ++ [t]) _ rfl (by simp) k)

private theorem Shape.unique (p : Shape ts x ws) (q : Shape ts y vs) :
    (x,ws) = (y,vs) := by
  rcases p with ⟨a,b,l⟩|⟨_,_,i,e⟩ <;> rcases q with ⟨c,d,r⟩|⟨_,_,j,f⟩
  · exact l.trans r.symm
  · exact (indivisible a b j).elim
  · exact (indivisible c d i).elim
  · obtain ⟨rfl,rfl⟩ := i.same j
    exact e.trans f.symm

private theorem agree (a : Fits c env x xs) (l : x ∈ direct)
    (b : Fits c env y ys) (r : y ∈ direct)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) :
    x = y ∧ xs.map width = ys.map width := by
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp l
  obtain ⟨_,v,rfl⟩ := List.mem_map.mp r
  obtain ⟨_,_,rfl,_,i⟩ := Holes.stripWord a
  obtain ⟨_,_,rfl,_,j⟩ := Holes.stripWord b
  obtain ⟨_,_,rfl,_,i⟩ := Holes.stripLast i
  obtain ⟨_,_,rfl,_,j⟩ := Holes.stripLast j
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Node.span,List.singleton_append] at eq
  have same := (List.append_inj' (List.cons.inj eq).2 rfl).1
  have h := decodeClause i u
  rw [same] at h
  obtain ⟨rfl,sizes⟩ := Prod.mk.inj (h.unique (decodeClause j v))
  exact ⟨rfl,by rw [List.map_cons,List.map_cons,List.map_append,List.map_append,sizes];rfl⟩

theorem exportDeclaration (c : Config) : Safe c 2 2 2 .ExportDeclaration := by
  rintro w ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩
  have eq := p.span.trans q.span.symm
  have ax := p.children rfl
  have bx := q.children rfl
  rw [splitRows] at l r
  rcases List.mem_append.mp l with l|l <;> rcases List.mem_append.mp r with r|r
  · obtain ⟨e,k⟩ := agree a l b r eq
    exact bad.elim (fun h => h.1 e) (fun h => h.2.2 k)
  · exact incompatible l r a ax b bx eq
  · exact incompatible r l b bx a ax eq.symm
  · rcases bad with ⟨ne,_⟩|⟨_,no,_⟩
    · exact ne (Comma.choose (choose c) l r a ax b bx eq)
    · rw [List.all_eq_true.mp (fixedOther c) _ l] at no
      contradiction

end Ecma262.Runtime.SourceAgreement.Localization.ModuleSites
