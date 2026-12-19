module

public import Ecma262.Grammar.TokenAudit.EscapedIdentifier.Early

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.IdentifierEarlyAudit
open IdentifierNames TokenAudit TokenAudit.EscapedName
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- One point of an already delimited name. The branch for Unicode
escapes uses the complete fixed or braced production. No contextual
keyword or position restrictions are part of this raw decoding. -/
def next : Source → Option (CodePoint × Source)
  | [] => none
  | x::xs => if x = 92 then do
      let k ← width true 92 xs
      let p ← identifierCodePoint (92::(xs.take k).map Fin.val)
      return (p,xs.drop k)
    else some (x,xs)

/-- A left-to-right reading of the original, unnormalized source. -/
inductive Reading : Source → Source → Source → Prop
  | stop : Reading xs xs []
  | more : next xs = some (p,ys) → Reading ys tail ps → Reading xs tail (p::ps)

variable {c : Config} {nt : NT} {ρ : Env} {b : Bool}
  {src xs ys ps qs part tail : Source} {p : CodePoint} {t : Token}

theorem Reading.unique (a : Reading src [] ps) (b : Reading src [] qs) : ps = qs := by
  generalize eq : ([] : Source) = last at a b
  induction a generalizing qs with
  | stop =>
    cases b with
    | stop => rfl
    | more first => subst_vars;contradiction
  | more first _ ih =>
    cases b with
    | stop => subst_vars;contradiction
    | more one others =>
      cases Option.some.inj (first.symm.trans one)
      rw [ih eq others]

theorem Reading.snoc (earlier : Reading src xs ps) (last : next xs = some (p,tail)) :
    Reading src tail (ps ++ [p]) := by
  induction earlier with
  | stop => exact .more last .stop
  | more first _ ih => exact .more first (ih last)

private theorem nonempty (read : lexical c (RawName.letter b) (part ++ xs) xs) : part ≠ [] := by
  rintro rfl
  cases xs with
  | nil =>
    cases b with
    | false => exact Nat.not_lt_zero _ (RawName.part_smaller read)
    | true => exact EscapedName.nonempty (RawName.name_iff.mpr (.inl read))
  | cons x xs =>
    obtain ⟨n,ok⟩ := width_present read
    obtain ⟨front,tail,shape,_,rule⟩ := width_exact ok c
    have eq := (rule _).mp read
    subst tail
    have len := congrArg List.length shape
    simp at len;omega

theorem one (read : lexical c (RawName.letter b) (part ++ xs) xs)
    (dec : identifierCodePoint (part.map Fin.val) = some p) :
    next (part ++ xs) = some (p,xs) := by
  have ne := nonempty read
  cases part with
  | nil => contradiction
  | cons x rest =>
    rw [List.cons_append] at read ⊢
    by_cases slash : x = 92
    · subst x
      obtain ⟨n,hit⟩ := width_present read
      obtain ⟨front,tail,shape,len,rule⟩ := width_exact hit c
      cases (rule _).mp read
      cases List.append_cancel_right shape
      subst n
      have ok : width true 92 (rest ++ xs) = some rest.length := by
        simpa [width] using hit
      change identifierCodePoint (92::rest.map Fin.val) = some p at dec
      simp [next,ok,dec]
    · have er : rest = [] := List.append_cancel_right
        (show rest ++ xs = [] ++ xs from ((RawName.raw b slash).mp read).2.symm)
      subst rest
      have eq : asPoint x.val = some x := dite_eq_left x.isLt
      have same : x = p := Option.some.inj (eq.symm.trans dec)
      rw [next,ite_eq_right slash,same];rfl

private theorem firstCall {front remaining : Stream}
    (ok : Derives c ρ [.call (RawName.letter b) []] (front ++ remaining) remaining)
    (shape : input src = front ++ remaining)
    (ending : input tail = remaining)
    (point : Letter c b (spelling front) p) : next src = some (p,tail) := by
  obtain ⟨xs,ys,rfl,left,right⟩ := List.map_eq_append_iff.mp shape
  cases Notation.input_inj (ending.trans right.symm)
  subst front remaining
  apply one (b := b) (c := c)
  · unfold lexical
    rw [show input (xs ++ tail) = input xs ++ input tail from List.map_append]
    exact Notation.call_change (ρ := ρ) (args := []) rfl ok
  · rw [←Notation.spelling_input]
    exact point.point

private theorem link {rule : Rule} {ts rest : Stream}
    (r : rule ∈ productions c .IdentifierName)
    (d : Derivation c (productions c) ρ rule.rhs ts rest)
    (shape : input src = ts) (ending : input tail = rest)
    {span : Stream} {env : Env}
    (dec : Decodes c (.production .IdentifierName span env d.forest) ps) :
    Reading src tail ps := by
  generalize size : sizeOf d = n
  induction n using Nat.strongRecOn generalizing ρ rule ts rest tail span env ps with
  | ind n ih =>
    change rule ∈ rulesIdentifierName at r
    simp only [rulesIdentifierName,List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl|rfl
    · cases d with
      | call member onRow child check endp =>
        cases endp
        cases dec with
        | first point =>
          exact .more (firstCall ⟨.call member onRow child check .done⟩ shape ending point) .stop
    · cases d with
      | @call _ _ _ _ front mid _ _ row _ left _ nextPart =>
        obtain ⟨before,after,_,_,rem⟩ := List.map_eq_append_iff.mp shape
        cases nextPart with
        | call member onRow child check endp =>
          cases endp
          cases dec with
          | more prior point =>
            have start := ih (sizeOf left) (by subst n; simp; omega) row left shape rem prior rfl
            exact start.snoc (firstCall ⟨.call member onRow child check .done⟩ rem ending point)

/-- Every parse of the same token gives exactly the same code points
before applying lexical early errors. This connects the specification's
left-recursive SDO to a reading in source order. -/
theorem spelling_of (d : Parse c .IdentifierName [] (input src))
    (dec : Decodes c (root d) ps) : Reading src [] ps := by
  generalize eq : input src = ts at d
  cases d with
  | call r _ sub _ last =>
    cases last
    exact link r sub eq rfl dec

theorem unique {c' : Config} (d : Parse c .IdentifierName [] (input src))
    (e : Parse c' .IdentifierName [] (input src)) :
    codePoints (root d) = codePoints (root e) ∧
    identifierCodePoints (root d) = identifierCodePoints (root e) := by
  obtain ⟨ps,first⟩ := decoded d
  obtain ⟨qs,second⟩ := decoded e
  cases (spelling_of d first).unique (spelling_of e second)
  refine ⟨first.raw.trans second.raw.symm,?_⟩
  by_cases ok : Allowed ps
  · exact ((first.result ps).mpr ⟨rfl,ok⟩).trans ((second.result ps).mpr ⟨rfl,ok⟩).symm
  · exact (first.error.mpr ok).trans (second.error.mpr ok).symm

end Ecma262.Grammar.IdentifierEarlyAudit
