module

public import Ecma262.Runtime.RegExpEscapeAudit.Pieces

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpEscapeAudit
open RegExp RegExp.Escape UTF16

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

private def fromNat (n : Nat) : Option Unit16 :=
  if h : n < 65536 then some ⟨n,h⟩ else none

private def two (a b : Unit16) :=
  NumericText.digitValue a.val * 16 + NumericText.digitValue b.val

/-- A left inverse on the image of RegExp.escape. This reads only
the forms produced by the encoder and is not a regexp parser. -/
def recover : Units → Option Units
  | [] => some []
  | u :: rest =>
    if u.val ≠ 92 then List.cons u <$> recover rest else
    match rest with
    | [] => none
    | x :: tail =>
      if x.val = 120 then
        match tail with
        | a :: b :: more => return (← fromNat (two a b)) :: (← recover more)
        | _ => none
      else if x.val = 117 then
        match tail with
        | a :: b :: c :: d :: more =>
          return (← fromNat (two a b * 256 + two c d)) :: (← recover more)
        | _ => none
      else return (← fromNat (Grammar.characterEscape x.val)) :: (← recover tail)

variable {src out tail rest : Units} {p : CodePoint} {first : Bool}

private theorem from_val (u : Unit16) : fromNat u.val = some u := by
  simp [fromNat,u.isLt]

private theorem intro_plain {u : Unit16} (ok : u.val ≠ 92) :
    recover (u :: tail) = List.cons u <$> recover tail := by
  rw [recover.eq_def]
  simp only [ite_eq_left ok]

theorem Piece.recovered (segment : Piece src out) (next : recover tail = some rest) :
    recover (out ++ tail) = some (src ++ rest) := by
  cases segment with
  | raw plain free =>
    simp only [List.cons_append,List.nil_append]
    rw [intro_plain free,next]; rfl
  | pair valid =>
    unfold lead trail at valid
    simp only [List.cons_append,List.nil_append]
    rw [intro_plain (by omega),intro_plain (by omega),next]; rfl
  | escaped ascii no meaning =>
    simp only [List.cons_append,List.nil_append]
    rw [recover.eq_def]
    simp only [show (92 : Unit16).val = 92 from rfl,ne_eq,not_true_eq_false,ite_false,
      no.1,no.2,meaning,from_val,next]
    rfl
  | @byte u small =>
    simp only [byteEscape,List.cons_append,List.nil_append]
    rw [recover.eq_def]
    have correct : two (hex (u.val/16)) (hex u.val) = u.val := byte_value small
    simp only [show (92 : Unit16).val = 92 from rfl,show (120 : Unit16).val = 120 from rfl,
      ne_eq,not_true_eq_false,ite_false,ite_true,correct,from_val,next]
    rfl
  | unicode u =>
    have correct :
        two (hex (u.val / 4096)) (hex (u.val / 256)) * 256 +
          two (hex (u.val / 16)) (hex u.val) = u.val := by
      simp only [two,value]
      omega
    rw [←RegExpEscapeAudit.unicode]
    simp only [unicodeEscape,List.cons_append,List.nil_append]
    rw [recover.eq_def]
    simp only [show (92 : Unit16).val = 92 from rfl,show (117 : Unit16).val = 117 from rfl,
      ne_eq,not_true_eq_false,ite_false,ite_true,correct,from_val,next,show (117 : Nat) ≠ 120 by decide]
    rfl

inductive Segments : Units → Units → Prop
  | nil : Segments [] []
  | cons {xs ys src out : Units} : Piece src out → Segments xs ys →
      Segments (src ++ xs) (out ++ ys)

theorem spelling {ps : List CodePoint} (first : Bool) :
    Segments (ps.flatMap encode) (spell first ps) := by
  induction ps generalizing first with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.flatMap_cons,spell,←ordinary]
    exact .cons (piece first p) (ih _)

theorem segments (s : JSString) : Segments s.val (RegExp.escape s) := by
  have proof := spelling (ps := stringToCodePoints s) true
  have encoded : (stringToCodePoints s).flatMap encode = s.val := by
    simp only [stringToCodePoints,List.flatMap_map]
    exact scan_roundtrip s.val
  rw [encoded] at proof
  have eq : spell true (stringToCodePoints s) = RegExp.escape s :=
    spelling_iff.mp ((escape_iff (c := {})).mpr rfl)
  rwa [eq] at proof

theorem Segments.recovered (proof : Segments src out) : recover out = some src := by
  induction proof with
  | nil => rfl
  | cons seg _ ih => exact seg.recovered ih

theorem Segments.scalar (proof : Segments src out) : JSON.Quote.ScalarText out := by
  induction proof with
  | nil => rfl
  | cons seg _ ih => exact seg.scalar ih

theorem Segments.size (proof : Segments src out) :
    src.length ≤ out.length ∧ out.length ≤ src.length * 6 := by
  induction proof with
  | nil => simp
  | cons seg _ ih =>
    have := seg.size
    rw [List.length_append,List.length_append]
    omega

theorem recovered (s : JSString) : recover (RegExp.escape s) = some s.val :=
  (segments s).recovered

theorem injective {s t : JSString} : RegExp.escape s = RegExp.escape t ↔ s = t := by
  constructor
  · intro eq
    exact Subtype.ext (Option.some.inj ((recovered s).symm.trans
      ((congrArg recover eq).trans (recovered t))))
  · rintro rfl; rfl

theorem well_formed {s t : JSString} (eq : t.val = RegExp.escape s) : wellFormed t = true := by
  rw [wellFormed,eq]
  exact (segments s).scalar

theorem size (s : JSString) :
    s.val.length ≤ (RegExp.escape s).length ∧ (RegExp.escape s).length ≤ s.val.length * 6 :=
  (segments s).size

end Ecma262.Runtime.RegExpEscapeAudit
