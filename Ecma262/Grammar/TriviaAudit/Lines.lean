module

public import Ecma262.Grammar.TriviaAudit.Reads

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

abbrev Line (p : CodePoint) := p ∈ ([10,13,8232,8233] : Source)

theorem line_iff : Line p ↔ p.val ∈ [10,13,8232,8233] := by
  have same : [10,13,8232,8233] = ([10,13,8232,8233] : Source).map Fin.val := rfl
  rw [same,List.mem_map]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,mem,h⟩ => Fin.ext h ▸ mem⟩

theorem contains : containsLT src = true ↔ ∃ p ∈ src, Line p := by
  simp only [containsLT,List.any_eq_true,List.contains_iff_mem,line_iff]

theorem append : containsLT (src ++ tail) = (containsLT src || containsLT tail) :=
  List.any_append

theorem point : containsLT [p] = true ↔ Line p := by simp [contains]

theorem cons : containsLT (p :: tail) = (containsLT [p] || containsLT tail) :=
  append (src := [p])

private theorem row (m : ⟨[],[.chars (chunk.map Fin.val)],.always⟩ ∈ productions c nt) :
    lexical c nt (chunk ++ rest) rest := by
  have h : Reads c [.chars (chunk.map Fin.val)] (chunk ++ rest) rest := (fixed chunk).mpr rfl
  exact Notation.alternative_iff.mpr ⟨_,input chunk,m,List.map_append,rfl,h,rfl⟩

theorem line : lexical c .LineTerminator src rest ↔ ∃ p, src = p :: rest ∧ Line p := by
  constructor
  · intro h
    obtain ⟨r,_,m,_,_,sub,_⟩ := Notation.alternative_iff.mp h
    change r ∈ rulesLineTerminator at m
    simp only [rulesLineTerminator,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨10,(fixed [10]).mp sub,by decide⟩
    · exact ⟨13,(fixed [13]).mp sub,by decide⟩
    · exact ⟨8232,(fixed [8232]).mp sub,by decide⟩
    · exact ⟨8233,(fixed [8233]).mp sub,by decide⟩
  · rintro ⟨p,rfl,m⟩
    apply row (chunk := [p])
    simp only [Line,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail

private theorem look : Reads c [.look false [[.word [[10]]]]] src rest ↔
    src = rest ∧ rest.head? ≠ some 10 := by
  have iff (s : Source) : [[Look.word [[10]]]].any (fun a => ahead a (input s)) = false ↔
      s.head? ≠ some 10 := by
    cases s with
    | nil => exact ⟨fun _ h => by contradiction,fun _ => rfl⟩
    | cons q qs =>
      have eq : q.val = 10 ↔ q = 10 := ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩
      simp [input,ahead,eq]
  constructor
  · rintro ⟨d⟩
    generalize h : input src = ts at d
    cases d with | look yes next => cases next; exact ⟨Notation.input_inj h,(iff rest).mp yes⟩
  · rintro ⟨rfl,ne⟩; exact ⟨.look ((iff _).mpr ne) .done⟩

/-- In LineTerminatorSequence, CR cannot match on its own before LF.
This lookahead is distinct from the one-point LineTerminator rule. -/
theorem sequence : lexical c .LineTerminatorSequence src rest ↔
    (∃ p, src = p :: rest ∧ Line p ∧ (p = 13 → rest.head? ≠ some 10)) ∨
      src = 13 :: 10 :: rest := by
  constructor
  · intro h
    obtain ⟨r,_,m,_,_,sub,_⟩ := Notation.alternative_iff.mp h
    change r ∈ rulesLineTerminatorSequence at m
    simp only [rulesLineTerminatorSequence,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨10,(fixed [10]).mp sub,by decide,fun h => by contradiction⟩
    · obtain ⟨mid,fst,later⟩ := (seq _).mp sub
      obtain ⟨rfl,no⟩ := look.mp later
      exact .inl ⟨13,(fixed [13]).mp fst,by decide,fun _ => no⟩
    · exact .inl ⟨8232,(fixed [8232]).mp sub,by decide,fun h => by contradiction⟩
    · exact .inl ⟨8233,(fixed [8233]).mp sub,by decide,fun h => by contradiction⟩
    · obtain ⟨mid,fst,later⟩ := (seq _).mp sub
      exact .inr (by rw [(fixed [13]).mp fst,(fixed [10]).mp later]; rfl)
  · rintro (⟨p,rfl,m,h⟩|rfl)
    · simp only [Line,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact row (chunk := [10]) (.head _)
      · refine Notation.alternative_iff.mpr ⟨_,input [13],.tail _ (.head _),rfl,rfl,?_,rfl⟩
        exact (seq _).mpr ⟨rest,(fixed [13]).mpr rfl,look.mpr ⟨rfl,h rfl⟩⟩
      · exact row (chunk := [8232]) (.tail _ (.tail _ (.head _)))
      · exact row (chunk := [8233]) (.tail _ (.tail _ (.tail _ (.head _))))
    · exact ⟨Derivation.call (part := input [13,10]) (ts := input rest)
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp)
        (.chars (ps := [13]) (ts := input (10::rest)) rfl
          (.chars (ps := [10]) (ts := input rest) rfl .done)) rfl .done⟩

end Ecma262.Grammar.TriviaAudit
