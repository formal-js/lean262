module

public import Ecma262.Grammar.StringNumeric.Whitespace

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

/-- Both runtime goals have the same outer whitespace grammar. -/
inductive Kind where
  | bigint | number

def Kind.goal : Kind → NT
  | .bigint => .StringIntegerLiteral
  | .number => .StringNumericLiteral

def Kind.middle : Kind → NT
  | .bigint => .StrIntegerLiteral
  | .number => .StrNumericLiteral

theorem Kind.rules (k : Kind) : productions {} k.goal =
    [⟨[],[blank],.always⟩, ⟨[],[blank,.call k.middle [],blank],.always⟩] := by
  cases k <;> rfl

def Allowed (xs : List Nat) :=
  ∀ c ∈ xs, c < 55296 ∨ (57344 ≤ c ∧ c < 65536)

theorem allowed_pad (before : Spaces left) (inside : Plain core) (after : Spaces right) :
    Allowed (left ++ core ++ right) := by
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with (h | h) | h
  · exact white_range (before c h)
  · have := inside c h
    omega
  · exact white_range (after c h)

/-- No surrogate is part of a successful numeric conversion. This direction
uses the UTF-16 decoder's exact reconstruction theorem on the parsed input. -/
theorem code_units (s : JSString)
    (valid : Allowed ((UTF16.stringToCodePoints s).map Fin.val)) :
    s.val.map Fin.val = (UTF16.stringToCodePoints s).map Fin.val := by
  have aux (rs : List UTF16.Read) (h : Allowed ((rs.map UTF16.Read.point).map Fin.val)) :
      (rs.flatMap (fun r => UTF16.encode r.point)).map Fin.val =
        (rs.map UTF16.Read.point).map Fin.val := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have good := h r.point.val (by simp)
      have lt : r.point.val < 65536 := by omega
      have rest := ih (fun c hc => h c (by simpa using Or.inr hc))
      simp only [List.flatMap_cons,List.map_append,List.map_cons,rest]
      rw [UTF16.encode,dite_eq_left lt]
      rfl
  exact (congrArg (List.map Fin.val) (UTF16.scan_roundtrip s.val)).symm.trans (aux _ valid)

/-- Conversely, scanning accepted code units as UTF-16 introduces no
pairing and yields exactly the terminals required by the grammar. -/
theorem input_units (s : JSString) (valid : Allowed (s.val.map Fin.val)) :
    input (UTF16.stringToCodePoints s) = tokens (s.val.map Fin.val) := by
  have one (u : Unit16) : UTF16.single u = point u.val := by
    exact Fin.ext (Nat.mod_eq_of_lt (by omega : u.val < 1114112)).symm
  unfold tokens UTF16.stringToCodePoints
  congr 1
  generalize s.val = us at *
  induction us using UTF16.scan.induct with
  | case1 => rfl
  | case2 u => simp [UTF16.scan,UTF16.readOne,one]
  | case3 u v rest h ih =>
    have := valid u.val (by simp)
    unfold UTF16.lead at h
    omega
  | case4 u v rest h ih =>
    have tail := ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
    simp only [UTF16.scan,dite_eq_right h,List.map_cons,UTF16.readOne,one] at tail ⊢
    rw [tail]

theorem Reads.parse (reads : Reads nt (s.val.map Fin.val)) (valid : Allowed (s.val.map Fin.val)) :
    Nonempty (RuntimeParse nt s) := by
  have derivation := reads.asArg no_args []
  rw [List.append_nil,← input_units s valid] at derivation
  exact derivation

theorem Kind.body_parse (k : Kind) (s : JSString) (plain : Plain (trim s))
    (ok : Reads k.middle (trim s)) : Nonempty (RuntimeParse k.goal s) := by
  obtain ⟨l,r,spell,before,after⟩ := trim_split s
  apply Reads.parse
  · rw [spell,List.append_assoc]
    refine Reads.always (rhs := [blank,.call k.middle [],blank])
      (by rw [k.rules]; exact .tail _ (.head _)) (spaces_reads before (ok.cons no_args ?_))
    simpa using spaces_reads after Accepts.done
  · rw [spell]
    exact allowed_pad before plain after

theorem Kind.empty_parse (k : Kind) (s : JSString) (empty : trim s = []) :
    Nonempty (RuntimeParse k.goal s) := by
  obtain ⟨l,r,spell,before,after⟩ := trim_split s
  rw [empty,List.append_nil] at spell
  have all : Spaces (s.val.map Fin.val) := by
    rw [spell]
    exact fun c h => (List.mem_append.mp h).elim (before c) (after c)
  apply Reads.parse
  · refine Reads.always (rhs := [blank]) (by rw [k.rules]; exact .head _) ?_
    simpa using spaces_reads all Accepts.done
  · exact fun c h => white_range (all c h)

theorem Child.form (ok : Child nt node) : ∃ ns, node = treeOf nt ns := by
  obtain ⟨_,_,_,ns,h,_⟩ := ok
  exact ⟨ns,h⟩

def Pad (ns : List Node) := ns = [] ∨ ∃ n, ns = [n] ∧ Child .StrWhiteSpace n

theorem Observed.blankOnly (ok : Observed [blank] ns) : Pad ns := by
  rcases ok.opt with skip | take
  · exact .inl skip.done
  · exact .inr (take.only no_args)

theorem Pad.whiteText (ok : Pad ns) : Spaces (ns.flatMap Node.text) := by
  rcases ok with rfl | ⟨n,rfl,good⟩
  · simp [Spaces]
  · simpa using spaces_sound n good

theorem Kind.pieces (k : Kind) (l r : List Node) (body : Node) (left : Pad l)
    (right : Pad r) (ok : Child k.middle body) :
    stringLiteralBody (l ++ body :: r) = some (some body) := by
  obtain ⟨ns,rfl⟩ := ok.form
  rcases left with rfl | ⟨x,rfl,hx⟩
  · rcases right with rfl | ⟨y,rfl,hy⟩
    · cases k <;> rfl
    · obtain ⟨_,rfl⟩ := hy.form; cases k <;> rfl
  · obtain ⟨_,rfl⟩ := hx.form
    rcases right with rfl | ⟨y,rfl,hy⟩
    · cases k <;> rfl
    · obtain ⟨_,rfl⟩ := hy.form; cases k <;> rfl

theorem Observed.splitBlank (h : Observed (blank :: rest) ns) :
    ∃ l tail, ns = l ++ tail ∧ Pad l ∧ Observed rest tail := by
  rcases h.opt with skip | take
  · exact ⟨[],_,rfl,.inl rfl,skip⟩
  · obtain ⟨node,tail,rfl,good,t⟩ := take.call no_args
    exact ⟨[node],tail,rfl,.inr ⟨node,rfl,good⟩,t⟩

theorem trim_observed (s : JSString) (l core r : List Nat)
    (spell : (UTF16.stringToCodePoints s).map Fin.val = l ++ core ++ r)
    (left : Spaces l) (plain : Plain core) (right : Spaces r) : trim s = core := by
  have valid := allowed_pad left plain right
  rw [← spell] at valid
  exact trim_body s l core r ((code_units s valid).trans spell) left right plain.clean

theorem Kind.parsed (k : Kind) (s : JSString) (p : RuntimeParse k.goal s) :
    ∃ ns, root p = treeOf k.goal ns ∧
      ((stringLiteralBody ns = some none ∧ trim s = []) ∨
      ∃ body, stringLiteralBody ns = some (some body) ∧ Child k.middle body ∧
        (Plain body.text → trim s = body.text)) := by
  obtain ⟨⟨r,m,_,ns,eq,h⟩,text⟩ := root_observed p
  rw [eq,tree_text] at text
  refine ⟨ns,eq,?_⟩
  rw [k.rules] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · refine .inl ⟨?_,trim_observed s (ns.flatMap Node.text) [] [] (by simpa using text.symm)
      h.blankOnly.whiteText (by simp [Plain]) (by simp [Spaces])⟩
    rcases h.blankOnly with rfl | ⟨node,rfl,ob⟩
    · rfl
    · obtain ⟨_,rfl⟩ := ob.form; rfl
  · obtain ⟨l,tail,rfl,left,t⟩ := h.splitBlank
    obtain ⟨body,rs,rfl,ob,right⟩ := t.call no_args
    refine .inr ⟨body,k.pieces l rs body left right.blankOnly ob,ob,fun good => ?_⟩
    exact trim_observed s _ _ _ (by simpa [List.append_assoc] using text.symm)
      left.whiteText good right.blankOnly.whiteText

end Ecma262.Grammar.StringNumeric
