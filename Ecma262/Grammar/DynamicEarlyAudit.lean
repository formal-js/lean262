module

public import Ecma262.Grammar.SourceCode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.DynamicEarlyAudit
open SourceCode UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {kind : DynamicKind} {params : List JSString} {body : JSString}

/-- The strings handed to the host and the three ParseText calls. A
missing intermediate string is kept separate from a parse error. -/
def assemble (kind : DynamicKind) (params : List JSString) (body : JSString) :
    Option (DynamicSource kind params body) := do
  let us := List.intercalate [44] (params.map Subtype.val)
  let bs := [10] ++ body.val ++ [10]
  if hi : us.length < 2^53 then
    if hj : bs.length < 2^53 then
      let joined : JSString := ⟨us,hi⟩
      let wrapped : JSString := ⟨bs,hj⟩
      let full := kind.assemble joined wrapped
      if hk : full.length < 2^53 then
        return ⟨joined,wrapped,⟨full,hk⟩,rfl,rfl,rfl⟩
      else none
    else none
  else none

theorem assembled (s : DynamicSource kind params body) :
    assemble kind params body = some s := by
  rcases s with ⟨⟨j,hj⟩,⟨b,hb⟩,⟨f,hf⟩,eq1,eq2,eq3⟩
  dsimp only at eq1 eq2 eq3
  subst j b f
  simp only [assemble, hj,hb,hf,↓reduceDIte]
  rfl

theorem unavailable : assemble kind params body = none ↔ ¬Nonempty (DynamicSource kind params body) := by
  constructor
  · rintro no ⟨s⟩; rw [assembled s] at no; contradiction
  · intro no; cases assemble kind params body with
    | none => rfl
    | some s => exact (no ⟨s⟩).elim

private def decode (us : Units) : Source := (UTF16.scan us).map Read.point

/-- The punctuation inserted by the constructor cannot consume half
of a surrogate pair from either neighboring argument. -/
private theorem delimiter (xs ys : Units) (u : Unit16)
    (left : ¬trail u) (right : ¬lead u) :
    decode (xs ++ u :: ys) = decode xs ++ single u :: decode ys := by
  have first : UTF16.scan (u::ys) = readOne u :: UTF16.scan ys := by
    cases ys <;> simp [UTF16.scan,right]
  have split : UTF16.scan (xs ++ u :: ys) = UTF16.scan xs ++ readOne u :: UTF16.scan ys := by
    induction xs using UTF16.scan.induct with
    | case1 => exact first
    | case2 v => simp [UTF16.scan,left,first]
    | case3 a b rest h ih => simp only [List.cons_append,UTF16.scan,h,true_and,↓reduceDIte,ih]
    | case4 a b rest h ih =>
      simp only [List.cons_append] at *
      simp only [UTF16.scan,h,↓reduceDIte,ih,List.cons_append]
  simp [decode,split,readOne]

theorem joined_points (s : DynamicSource kind params body) :
    stringToCodePoints s.joined = List.intercalate [44] (params.map stringToCodePoints) := by
  unfold stringToCodePoints
  rw [s.joined_eq]
  clear s
  induction params with
  | nil => rfl
  | cons arg rest ih =>
    cases rest with
    | nil => simp
    | cons second rest =>
      simp only [List.map_cons,List.intercalate_cons_cons,List.append_assoc,List.singleton_append] at ih ⊢
      change decode (arg.val ++ 44 :: _) = decode arg.val ++ 44 :: _
      rw [delimiter _ _ _ (by decide) (by decide)]
      change _ ++ 44 :: decode _ = _
      rw [← ih]; rfl

theorem body_points (s : DynamicSource kind params body) :
    stringToCodePoints s.bodyParse = 10 :: stringToCodePoints body ++ [10] := by
  unfold stringToCodePoints
  rw [s.body_eq]
  change decode (([10] ++ body.val) ++ [10]) = _
  rw [delimiter _ _ _ (by decide) (by decide),
    show decode ([10] ++ body.val) = 10 :: decode body.val from
      delimiter [] body.val 10 (by decide) (by decide)]
  rfl

/-- Exact code-point decomposition of the final parse, retaining
the source of both prior parses and both line-terminator barriers. -/
theorem full_points (s : DynamicSource kind params body) :
    stringToCodePoints s.full =
      (kind.head.map single ++ [32,97,110,111,110,121,109,111,117,115,40]) ++
      stringToCodePoints s.joined ++ [10,41,32,123] ++ stringToCodePoints s.bodyParse ++ [125] := by
  unfold stringToCodePoints
  rw [s.full_eq]
  let head := kind.head ++ [32,97,110,111,110,121,109,111,117,115]
  have first : decode head = kind.head.map single ++ [32,97,110,111,110,121,109,111,117,115] := by
    cases kind <;> rfl
  change decode (kind.assemble s.joined s.bodyParse) = _
  have start (xs : Units) (u : Unit16) (left : ¬trail u) (right : ¬lead u) :
      decode (u::xs) = single u :: decode xs := delimiter [] xs u left right
  unfold DynamicKind.assemble
  rw [show kind.head ++ [32,97,110,111,110,121,109,111,117,115,40] = head ++ [40] from by
    simp [head]]
  rw [List.append_assoc head, List.singleton_append, List.append_assoc head, List.append_assoc head,
    List.append_assoc head]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [delimiter _ _ _ (by decide) (by decide),first,
    delimiter _ _ _ (by decide) (by decide),
    start _ 41 (by decide) (by decide),
    start _ 32 (by decide) (by decide),
    start _ 123 (by decide) (by decide),
    delimiter _ _ _ (by decide) (by decide)]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rfl

end Ecma262.Grammar.DynamicEarlyAudit
