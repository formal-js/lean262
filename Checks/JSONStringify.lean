import Ecma262.Runtime.JSONStringify
import Ecma262.Runtime.Laws
namespace Checks.JSONStringify
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JSON

theorem hex_valid (n : Nat) : isHex (hexUnit n).val = true := by
  unfold hexUnit
  split <;> simp [isHex,JSON.digit] <;> omega

def nibble (u : Unit16) : Nat := if u.val < 58 then u.val - 48 else u.val - 87

theorem hex_inverse (n : Nat) : nibble (hexUnit n) = n % 16 := by
  unfold nibble hexUnit
  split <;> dsimp <;> split <;> omega

theorem unicode_escape_value (u : Unit16) :
    ((unicodeEscape u).drop 2).foldl (fun v d => 16 * v + nibble d) 0 = u.val := by
  simp [unicodeEscape,hex_inverse]
  omega

theorem escape_accepted (u : Unit16) (tail : Units) :
    stringTail (unicodeEscape u ++ tail) = stringTail tail := by
  change (isHex (hexUnit (u.val / 4096)).val && isHex (hexUnit (u.val / 256)).val &&
    isHex (hexUnit (u.val / 16)).val && isHex (hexUnit u.val).val && stringTail tail) = _
  simp [hex_valid]

theorem plain_accepted (u : Unit16) (bound : 32 ≤ u.val) (q : u.val ≠ 34)
    (b : u.val ≠ 92) (tail : Units) : stringTail (u :: tail) = stringTail tail := by
  rw [stringTail.eq_def]
  simp [bound,q,b]

theorem quote_point_accepted (p : CodePoint) (tail : Units) :
    stringTail (quotePoint p ++ tail) = stringTail tail := by
  unfold quotePoint
  split <;> try rfl
  split
  · exact escape_accepted _ _
  · unfold UTF16.encode
    split
    · exact plain_accepted _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) _
    · change stringTail (_ :: _ :: tail) = _
      rw [plain_accepted _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
          plain_accepted _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]

theorem quoted_valid (s : JSString) : rawToken (quotedUnits s) = true := by
  have terminal (points : List CodePoint) : stringTail (points.flatMap quotePoint ++ [34]) = true := by
    induction points with
    | nil => rfl
    | cons p rest ih =>
      rw [List.flatMap_cons,List.append_assoc,quote_point_accepted,ih]
  let ps := UTF16.stringToCodePoints s
  change (true && ((34 :: ps.flatMap quotePoint) ++ [34]).getLast?.any boundary &&
    stringTail (ps.flatMap quotePoint ++ [34])) = true
  rw [List.getLast?_concat,terminal]
  rfl

theorem cyclic_object (r : Realm) (state : SerializationRecord) (o : ObjectId)
    (seen : o ∈ state.stack) : serializeJSONObject r state o = .raise .typeError := by
  have reject : push state o = .raise .typeError := by simp [push,seen]
  unfold serializeJSONObject enterObject
  rw [reject]
  rfl

theorem cyclic_array (r : Realm) (state : SerializationRecord) (o : ObjectId)
    (seen : o ∈ state.stack) : serializeJSONArray r state o = .raise .typeError := by
  have reject : push state o = .raise .typeError := by simp [push,seen]
  unfold serializeJSONArray enterArray
  rw [reject]
  rfl

theorem skipped_object_field (f : Frame) (k : JSString) (ks : List JSString)
    (keys : f.remaining = .object ks) : appendMember f k none = .done f := by
  unfold appendMember; rw [keys]; rfl

theorem preserved_array_index (f : Frame) (k : JSString) (i n : Nat)
    (indices : f.remaining = .array i n) :
    appendMember f k none = .done {f with reversed := lit "null" :: f.reversed} := by
  unfold appendMember; rw [indices]; rfl

theorem raw_keeps_exponent : rawToken (lit "-0.010E+400").val = true := by decide
theorem raw_no_leading_zero : rawToken (lit "01").val = false := by decide
theorem raw_no_space : rawToken (lit "true ").val = false := by decide
theorem escape_lone : quotedUnits ⟨[0xD800,97,0xDC0F],by decide⟩ =
    (lit "\"\\ud800a\\udc0f\"").val := by decide
theorem preserve_pair : quotedUnits ⟨[0xD800,0xDC00],by decide⟩ =
    [34,0xD800,0xDC00,34] := by decide

theorem gap_uses_units (r : Realm) (s : JSString) :
    gapString r (.string s) = .done ⟨s.val.take 10, by rw [List.length_take]; omega⟩ := rfl

theorem gap_infinity (r : Realm) :
    gapString r (.number (.inf false)) = .done (lit "          ") := rfl

theorem gap_negative_infinity (r : Realm) :
    gapString r (.number (.inf true)) = .done JSString.empty := rfl

theorem pretty_members (o : ObjectId) :
    frameUnits
     {state := {gap := lit "  ",indent := lit "  "},owner := o,stepBack := JSString.empty,
      remaining := .object [],reversed := [lit "\"b\": false",lit "\"a\": true"]} =
      (lit "{\n  \"a\": true,\n  \"b\": false\n}").val := rfl

theorem stringify_boolean (r : Realm) (h : Heap) (wrapper : ObjectId)
    (fresh : h.objects wrapper = none) (b : Bool) :
    let base := Ordinary.create (some r.objectProto)
    let wrapped : Cell := {base := base.put (.str JSString.empty) ⟨.data (.boolean b) true,true,true⟩}
    Runs (objectDispatch r) h (stringify r (.boolean b) .undefined .undefined)
      ((h.set wrapper {base}).set wrapper wrapped)
      (.ok (.string (if b then lit "true" else lit "false"))) := by
  intro base wrapped
  let blank : Cell := {base}
  let before := h.set wrapper blank
  let after := before.set wrapper wrapped
  have initial : before.objects wrapper = some blank := Heap.get_set _ _ _
  have filled : after.objects wrapper = some wrapped := Heap.get_set _ _ _
  refine .step (.alloc fresh) ?_
  refine .step (.invoke initial (body := saveChange wrapper blank (true,wrapped.base)) rfl
    (.step (.write initial) .done)) ?_
  let text := if b then lit "true" else lit "false"
  let next : Machine := (.deliver (some text),[])
  refine .loop (.more (next := next) (h' := after) ?_ (.stop (result := some text) .done)) .done
  refine .step (response := .ok (.boolean b)) (h' := after) (.invoke filled (body := ordinaryGet wrapper (.str JSString.empty) (.object wrapper))
    rfl ?_) .done
  exact .step (.invoke filled (body := .done (wrapped.base.own (.str JSString.empty))) rfl .done) .done

end Checks.JSONStringify
