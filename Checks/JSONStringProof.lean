import Ecma262.Runtime.JSONStringProof

namespace Checks.JSONStringProof
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JSON
open Recursion Serialization

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

theorem quote_result (δ : Dispatch) (h h' : Heap) (s out : JSString)
    (choice : NumericText.Choice) (run : Runs δ h (quoteJSONString s) h' (.ok out)) :
    h' = h ∧ UTF16.wellFormed out = true ∧
    Parser.document choice out = some (.atom out (.string s)) ∧
    s.val.length + 2 ≤ out.val.length ∧ out.val.length ≤ 6 * s.val.length + 2 := by
  obtain ⟨rfl,spell⟩ := Quote.runs_iff.mp run
  refine ⟨rfl,?_,Quote.roundtrip choice s out spell,?_⟩
  · rw [UTF16.wellFormed,spell]; exact Quote.well_formed s
  · rw [spell]; exact Quote.length_bound s

theorem raw_round_trip (r : Realm) (h : Heap) (o wrapper : ObjectId) (s : JSString)
    (valid : Grammar.JSONText.Ends s.val ∧ Grammar.JSONText.Document s.val)
    (fresh : h.objects o = none) (available : h.objects wrapper = none) (ne : wrapper ≠ o) :
    ∃ first last, Runs (objectDispatch r) h (rawJSON r (.string s)) first (.ok (.object o)) ∧
      Runs (objectDispatch r) first (isRawJSON (.object o)) first (.ok (.boolean true)) ∧
      Runs (objectDispatch r) first (stringify r (.object o) .undefined .undefined)
        last (.ok (.string s)) := by
  obtain ⟨create,test⟩ := Raw.success r h o s fresh ((Grammar.JSONText.raw_exact _).mpr valid)
  have free : (Raw.after h o s).objects wrapper = none := by
    unfold Raw.after
    simp only [Heap.get_other _ _ _ _ ne,available]
  obtain ⟨last,serialize⟩ := Raw.serialize r (Raw.after h o s) o wrapper s (Heap.get_set _ _ _) free
  exact ⟨_,last,create,test,serialize⟩

/- A real proxy revocation callback doubles as the getter for array[0].
It returns undefined and revokes the proxy at array[1]. Attempting to
fetch the second element's toJSON then throws, preserving both writes. -/
def revoker (r : Realm) (p : Option ObjectId) : Cell :=
  let base := ((Ordinary.create (some r.functionProto)).put lengthKey
    ⟨.data (.number .zero) false,false,true⟩).put (key "name")
      ⟨.data (.string JSString.empty) false,false,true⟩
  {base,realm := some r,initialName := some JSString.empty,callable := true,flavor := .revoker p}

def array (g p : ObjectId) : Cell :=
  {base := ((arrayBase none 2).put (key "0") ⟨.accessor (some g) none,true,true⟩).put
    (key "1") ⟨.data (.object p) true,true,true⟩,flavor := .array}

def proxy (pair : Option (ObjectId × ObjectId)) : Cell :=
  {base := Ordinary.create none,flavor := .proxy pair}

def revoked (h : Heap) (r : Realm) (g p : ObjectId) : Heap :=
  (h.set g (revoker r none)).set p (proxy none)

variable {r : Realm} {o g p t u : ObjectId} {h : Heap}

theorem start (r : Realm) (arr : h.objects o = some (array g p)) :
    Runs (objectDispatch r) h (enterArray r {} o) h
      (.ok ⟨{stack := [o]},o,JSString.empty,.array 0 2,[]⟩) := by
  apply Effects.array_iff.mpr
  refine ⟨{stack := [o]},2,⟨by simp,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
  have length : Runs (objectDispatch r) h (get o lengthKey) h
      (.ok (.number (Number.ofInt 2))) := by
    refine .step (.invoke arr (body := ordinaryGet o lengthKey (.object o)) rfl ?_) .done
    exact .step (.invoke arr (body := .done ((array g p).base.own lengthKey)) rfl .done) .done
  apply Runs.bind_normal length
  let n := Number.ofInt 2
  change Runs _ h (.done (Number.ofInt ((Extended.finite n.intForBits).clamp (2^53 - 1))).intForBits.toNat)
    h (.ok 2)
  have two : (Number.ofInt ((Extended.finite n.intForBits).clamp (2^53 - 1))).intForBits.toNat = 2 :=
    by unfold n; decide
  rw [two]; exact .done

theorem get_zero (arr : h.objects o = some (array g p))
    (getter : h.objects g = some (revoker r (some p)))
    (present : h.objects p = some (proxy (some (t,u)))) (diff : p ≠ g) :
    Runs (objectDispatch r) h (serializeJSONProperty r {stack := [o]} (lit "0") o)
      (revoked h r g p) (.ok none) := by
  have read : Runs (objectDispatch r) h (get o (key "0")) (revoked h r g p) (.ok .undefined) := by
    have live : (h.set g (revoker r none)).objects p = some (proxy (some (t,u))) :=
      (Heap.get_other _ _ _ _ diff).trans present
    refine .step (.invoke arr (body := ordinaryGet o (key "0") (.object o)) rfl ?_) .done
    refine .step (.invoke arr (body := .done ((array g p).base.own (key "0"))) rfl .done) ?_
    refine .step (.read getter) ?_
    refine .step (.invoke getter (body := revoke g (revoker r (some p)) (some p)) rfl ?_) .done
    exact .step (.write getter) (.step (.read live) (.step (.write live) .done))
  exact Effects.suppress (.bind_normal read .done)

theorem get_one (r : Realm) (arr : h.objects o = some (array g p))
    (gone : h.objects p = some (proxy none)) :
    Runs (objectDispatch r) h (serializeJSONProperty r {stack := [o]} (lit "1") o)
      h (.error (.fault .typeError)) := by
  have read : Runs (objectDispatch r) h (get o (key "1")) h (.ok (.object p)) := by
    refine .step (.invoke arr (body := ordinaryGet o (key "1") (.object o)) rfl ?_) .done
    exact .step (.invoke arr (body := .done ((array g p).base.own (key "1"))) rfl .done) .done
  have bad : Runs (objectDispatch r) h (Effects.applyToJSON r (lit "1") (.object p))
      h (.error (.fault .typeError)) :=
    .step (.invoke gone (body := .raise .typeError) rfl .done) .done
  have fail : Runs (objectDispatch r) h (transformed r {stack := [o]} (lit "1") o)
      h (.error (.fault .typeError)) :=
    Effects.transformed_iff.mpr (.inr ⟨_,_,read,.inl ⟨_,bad,rfl⟩⟩)
  exact run_iff.mpr (.error (.bind_abrupt (p := visitProperty r {stack := [o]} (lit "1") o)
    (.bind_abrupt fail)))

theorem mutation (arr : h.objects o = some (array g p))
    (getter : h.objects g = some (revoker r (some p)))
    (present : h.objects p = some (proxy (some (t,u))))
    (diff : p ≠ g) (og : o ≠ g) (op : o ≠ p) :
    Runs (objectDispatch r) h (serializeJSONArray r {} o)
      (revoked h r g p) (.error (.fault .typeError)) := by
  have kept : (revoked h r g p).objects o = some (array g p) := by
    rw [revoked,Heap.get_other _ _ _ _ op,Heap.get_other _ _ _ _ og,arr]
  let f : Frame := ⟨{stack := [o]},o,JSString.empty,.array 0 2,[]⟩
  let next := {f with remaining := .array 1 2,reversed := [lit "null"]}
  apply Runs.bind_normal (start r arr)
  apply Runs.bind_abrupt (p := run r (.next f))
  apply (member_iff (array_decision _ _ _ (f := f) (i := 0) (n := 2) (k := lit "0") rfl
    (by decide) (by decide) (by decide +kernel))).mpr
  refine .inr ⟨_,_,get_zero arr getter present diff,.inr ⟨next,.done,?_⟩⟩
  apply (member_iff (array_decision _ _ _ (f := next) (i := 1) (n := 2) (k := lit "1") rfl
    (by decide) (by decide) (by decide +kernel))).mpr
  exact .inl ⟨_,get_one r kept (Heap.get_set _ _ _),rfl⟩


def cyclic (o : ObjectId) : Cell :=
  {base := (Ordinary.create none).put (key "self") ⟨.data (.object o) true,true,true⟩}

/-- The same edge is rejected without a callback and suppressed when
a callable returning undefined is supplied. In both runs Get and
GetV("toJSON") precede the cycle check. -/
theorem cyclic_replacer (present : h.objects o = some (cyclic o))
    (fn : h.objects g = some (revoker r none)) :
    Runs (objectDispatch r) h (serializeJSONProperty r {stack := [o]} (lit "self") o)
      h (.error (.fault .typeError)) ∧
    Runs (objectDispatch r) h
      (serializeJSONProperty r {stack := [o],replacer := some g} (lit "self") o) h (.ok none) := by
  have self : Runs (objectDispatch r) h (get o (key "self")) h (.ok (.object o)) := by
    refine .step (.invoke present (body := ordinaryGet o (key "self") (.object o)) rfl ?_) .done
    exact .step (.invoke present (body := .done ((cyclic o).base.own (key "self"))) rfl .done) .done
  have toJSON : Runs (objectDispatch r) h (Effects.applyToJSON r (lit "self") (.object o))
      h (.ok (.object o)) := by
    refine .step (response := .ok .undefined)
      (.invoke present (body := ordinaryGet o (key "toJSON") (.object o)) rfl ?_) .done
    exact .step (.invoke present (body := .done none) rfl .done)
      (.step (.invoke present (body := .done none) rfl .done) .done)
  constructor
  · have identity : Runs (objectDispatch r) h (transformed r {stack := [o]} (lit "self") o)
        h (.ok (.object o)) :=
      Effects.transformed_iff.mpr (.inr ⟨_,_,self,.inr ⟨_,_,toJSON,.done⟩⟩)
    exact Effects.cycle identity present rfl .done (.step (.read present) .done)
      (.step (.invoke present (body := .done false) rfl .done) .done) (by simp)
  · apply Effects.suppress
    refine Effects.replaced self toJSON (f := g) rfl ?_
    exact .step (.read fn) (.step (.invoke fn (body := .done .undefined) rfl .done) .done)

theorem spacing_can_split_pair (r : Realm) :
    let input : JSString := ⟨[32,32,32,32,32,32,32,32,32,0xD83D,0xDE00],by decide⟩
    let gap : JSString := ⟨[32,32,32,32,32,32,32,32,32,0xD83D],by decide⟩
    UTF16.wellFormed input = true ∧ gapString r (.string input) = .done gap ∧
      UTF16.wellFormed gap = false := ⟨rfl,rfl,rfl⟩

end Checks.JSONStringProof
