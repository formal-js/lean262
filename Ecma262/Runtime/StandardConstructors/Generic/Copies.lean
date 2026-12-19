module

public import Ecma262.Runtime.StandardConstructors.Generic.Mutable

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors.Generic
open StandardObjects ArrayFn
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h final : Heap} {o fresh cb methodId : ObjectId} {fn c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
  {n : Nat} {w : Bool}

open ArrayInstances
open DestructuringAudit.Fresh (install)
open ArrayLiteralAudit (extended)

def blank (r : Realm) (n : Nat) := initial r n

theorem newViaSpecies (found : h.objects o = some c)
    (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (free : h.objects fresh = none) (r : Realm) :
    Runs (ecmaDispatch caller opts host policy) h (arraySpeciesCreate r o 0)
      (h.set fresh (blank r 0)) (.ok fresh) := by
  have no : Runs (ecmaDispatch caller opts host policy) h (isArray (.object o)) h (.ok false) := by
    refine .step (.invoke found (body := .done false) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  apply Runs.bind_normal no
  exact .step (.alloc free) .done

def flattened (mapped : Bool) : ArrayMethod := if mapped then .flatMap else .flat

theorem flatten (r : Realm) (mapped : Bool) (found : h.objects o = some receiverCell)
    (callback : h.objects cb = some fn) (ok : fn.callable = true)
    (free : h.objects fresh = none) :
    Runs (ecmaDispatch caller opts host policy) h (arrayMethod r (flattened mapped) (.object o)
      (if mapped then [.object cb] else [])) (h.set fresh (blank r 0)) (.ok (.object fresh)) := by
  let d := ecmaDispatch caller opts host policy
  have check : Runs d h (checkCallback (.object cb)) h (.ok ()) := by
    refine .step (.read callback) ?_
    simp only [Program.bind,ok];exact .done
  have species : Runs d h (arraySpeciesCreate r o 0)
      (h.set fresh (blank r 0)) (.ok fresh) := newViaSpecies found rfl rfl free r
  have complete (mapper : Option (Value × Value)) :
      Runs d (h.set fresh (blank r 0)) (flattenIntoArray r fresh o 0 0 (.finite 1) mapper)
        (h.set fresh (blank r 0)) (.ok 0) :=
    .loop (.more (next := (0,[])) .done (.stop .done)) .done
  cases mapped <;> apply Runs.bind_normal (ordinary found r).2
  · exact Runs.bind_normal (k := fun obj => Program.bind
      (flattenIntoArray r obj o 0 0 (.finite 1)) (fun _ => .done (Value.object obj))) species
      (Runs.bind_normal (complete none) .done)
  · apply Runs.bind_normal check
    apply Runs.bind_normal species
    exact Runs.bind_normal (complete (some (.object cb,.undefined))) .done

def emptyCopy (r : Realm) (h : Heap) (fresh : ObjectId) :=
  (h.set fresh (blank r 0)).set fresh (extended (blank r 0) 0)

theorem copyLength (r : Realm) (h : Heap) (fresh : ObjectId) :
    Runs (ecmaDispatch caller opts host policy) (h.set fresh (blank r 0))
      (setLength fresh 0) (emptyCopy r h fresh) (.ok ()) :=
  (Array.length_set (TemplateAudit.ecma _ _ _ _) (Heap.get_set h fresh (blank r 0))
    (Array.fresh r r.arrayProto (n := 0) (by decide)) 0 (by decide)).1

theorem sliced (r : Realm) (found : h.objects o = some receiverCell)
    (free : h.objects fresh = none) :
    Runs (ecmaDispatch caller opts host policy) h (arrayMethod r .slice (.object o) [])
      (emptyCopy r h fresh) (.ok (.object fresh)) := by
  have built := newViaSpecies (caller := caller) (opts := opts) (host := host) (policy := policy)
    found rfl rfl free r
  apply Runs.bind_normal (ordinary found r).2
  simp only [copySparse,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  exact Runs.bind_normal (k := fun obj => Program.bind (setLength obj 0)
    (fun _ => .done (Value.object obj))) built (Runs.bind_normal (copyLength ..) .done)

theorem spliced (r : Realm) (found : h.objects o = some (sized 0 true))
    (free : h.objects fresh = none) :
    Runs (ecmaDispatch caller opts host policy) h (arrayMethod r .splice (.object o) [])
      ((emptyCopy r h fresh).set o (lengthCell (sized 0 true) 0)) (.ok (.object fresh)) := by
  have ne : o ≠ fresh := by rintro rfl;rw [found] at free; contradiction
  have kept : (emptyCopy r h fresh).objects o = some (sized 0 true) := by
    simp [emptyCopy,Heap.set,ne,found]
  let d := ecmaDispatch caller opts host policy
  have built := newViaSpecies (caller := caller) (opts := opts) (host := host) (policy := policy)
    found rfl rfl free r
  have last : Runs d (emptyCopy r h fresh) (setLength o 0)
      ((emptyCopy r h fresh).set o (lengthCell (sized 0 true) 0)) (.ok ()) :=
    storeLength kept rfl rfl (size 0 true).2.2.1 0
  apply Runs.bind_normal (asReceiver found rfl rfl (size 0 true).2.2.1 (by decide) r)
  simp only [copySparse,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  exact Runs.bind_normal (k := fun obj => Program.bind (setLength obj 0)
      (fun _ => Program.bind (setLength o 0) (fun _ => .done (Value.object obj))))
    built (Runs.bind_normal (copyLength ..) (Runs.bind_normal last .done))

def single (r : Realm) (n : Nat) (v : Value) := install (blank r n) n 0 (key "0") v

theorem makeSingle (r : Realm) (h : Heap) (fresh : ObjectId) (v : Value)
    (small : n < 2^32) :
    Runs (ecmaDispatch caller opts host policy) (h.set fresh (blank r n))
      (createDataPropertyOrThrow fresh (key "0") v)
      ((h.set fresh (blank r n)).set fresh (single r n v)) (.ok ()) ∧
    Array.Contents r.arrayProto (max n 1) [v] (single r n v) := by
  have state := Array.fresh r r.arrayProto small
  obtain ⟨s,render⟩ := Number.ToString.total (Number.ofInt (0 : Nat)) decimal
  have idx := (DestructuringAudit.Fresh.array_index render).mpr ⟨rfl,by decide⟩
  have keyEq := index_unique idx (show Ordinary.arrayIndex (key "0") = some 0 from by decide +kernel)
  unfold single
  rw [← keyEq]
  exact ⟨(state.ready.definition (TemplateAudit.ecma _ _ _ _)
    (Heap.get_set h fresh (blank r n)) render v).run,state.add v idx render⟩

/-- Array.prototype.with can replace an absent index on an ordinary
object even when the receiver's length property is not writable. -/
theorem replacement (r : Realm) (found : h.objects o = some (sized 1 w))
    (free : h.objects fresh = none) (v : Value) :
    Runs (ecmaDispatch caller opts host policy) h
      (arrayMethod r .replaceAt (.object o) [.undefined,v])
      ((h.set fresh (blank r 1)).set fresh (single r 1 v)) (.ok (.object fresh)) := by
  let d := ecmaDispatch caller opts host policy
  have put := (makeSingle (caller := caller) (opts := opts) (host := host) (policy := policy)
    r h fresh v (n := 1) (by decide)).1
  apply Runs.bind_normal (asReceiver found rfl rfl (size 1 w).2.2.1 (by decide) r)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  rw [show List.range' 0 ((1 - 0 + 1 - 1) / 1) = [0] from rfl]
  simp only [List.forIn_cons,Bind.bind,Program.bind_assoc]
  refine .step (.alloc free) ?_
  have key := zeroKey d (h.set fresh (blank r 1))
  apply Runs.bind_normal key
  exact Runs.bind_normal (Runs.bind_normal (k := fun _ => .done (ForInStep.yield PUnit.unit)) put .done) .done

def concatenated (r : Realm) (h : Heap) (fresh o : ObjectId) :=
  let cell := single r 0 (.object o)
  ((h.set fresh (blank r 0)).set fresh cell).set fresh (extended cell 1)

/-- Without @@isConcatSpreadable the ordinary receiver is itself the
single element. Reading that symbol and IsArray occur after allocation. -/
theorem concat (r : Realm) (found : h.objects o = some receiverCell)
    (free : h.objects fresh = none) :
    Runs (ecmaDispatch caller opts host policy) h (arrayMethod r .concat (.object o) [])
      (concatenated r h fresh o) (.ok (.object fresh)) := by
  let d := ecmaDispatch caller opts host policy
  let mid := h.set fresh (blank r 0)
  have ne : o ≠ fresh := by rintro rfl;rw [found] at free; contradiction
  have live : mid.objects o = some receiverCell := by simp [mid,Heap.set,ne,found]
  have spread : Runs d mid (isConcatSpreadable r (.object o)) mid (.ok false) := by
    refine .step (h' := mid) (response := .ok .undefined) (.invoke live (body := ordinaryGet o (.sym r.isConcatSpreadableSymbol)
      (.object o)) rfl ?_) ?_
    · exact .step (.invoke live (body := .done none) rfl .done)
        (.step (.invoke live (body := .done none) rfl .done) .done)
    · exact .step (.invoke live (body := .done false) rfl .done) .done
  have built : Runs d h (arraySpeciesCreate r o 0) mid (.ok fresh) :=
    newViaSpecies found rfl rfl free r
  obtain ⟨write,full⟩ := makeSingle (caller := caller) (opts := opts) (host := host)
    (policy := policy) r h fresh (.object o) (n := 0) (by decide)
  have len := (Array.length_set (TemplateAudit.ecma caller opts host policy)
    (Heap.get_set mid fresh _) full 0 (by decide)).1
  change Runs d h (ArrayFn.concat r (.object o) []) _ _
  simp only [ArrayFn.concat,List.forIn_cons,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal (show Runs d h (toObject r (.object o)) h (.ok o) from .done)
  apply Runs.bind_normal built
  apply Runs.bind_normal spread
  simp only [Bool.false_eq_true,ite_false,show ¬ (0:Nat) ≥ 2^53-1 by decide,Program.bind_assoc]
  apply Runs.bind_normal (zeroKey d mid)
  apply Runs.bind_normal write
  exact Runs.bind_normal (k := fun _ => .done (Value.object fresh)) len .done

end Ecma262.Runtime.StandardConstructors.Generic
