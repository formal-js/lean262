module

public import Ecma262.Runtime.TypedCopy.Preserved

@[expose] public section

namespace Ecma262.Runtime.TypedCopy.Overlap
open ReferenceRecords Memory
open TypedConstructors (localBuffer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

/-- A test heap with two genuine fixed-length views sharing one local
buffer and an Object constructor bound to the second view. -/
def exampleCall (r : Realm) (x : Fin 256) (xs : Bytes) : Program Value := do
  let buf ← alloc (localBuffer r .u8 (xs.length+1) (x::xs))
  let dest ← alloc (target r buf xs.length)
  let ctor ← alloc {base := Ordinary.create (some r.functionProto)
                    flavor := .bound r.objectConstructor .null [.object dest]
                    callable := true
                    constructor := true}
  write ctor (bound r dest ctor)
  let src ← alloc (source r buf ctor xs.length)
  TypedPublic.publicCall r (lit "slice") (.object src) []

variable {r base : Realm} {h : Heap} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {n : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

theorem example_run (standard : FundamentalConstructors.Installed r h .object)
    (arr : Flatten.Installed r h) (ins : TypedConstructors.Abstract r h)
    (space : ∀ i ≥ n, h.objects ⟨i⟩ = none) (x : Fin 256) (xs : Bytes)
    (small : xs.length+1 < 2^53) :
    ∃ final, Runs dispatch h (exampleCall r x xs) final (.ok (.object ⟨n+1⟩)) ∧
      final.contexts = h.contexts ∧ final.objects ⟨n⟩ = some (finalBuffer r x xs.length) ∧
      final.objects ⟨n+1⟩ = some (target r ⟨n⟩ xs.length) ∧ Preserved h final := by
  let b := ObjectId.mk n
  let d := ObjectId.mk (n+1)
  let c := ObjectId.mk (n+2)
  let s := ObjectId.mk (n+3)
  let v : Cell := {base := Ordinary.create (some r.functionProto)
                   flavor := .bound r.objectConstructor .null [.object d]
                   callable := true
                   constructor := true}
  let a := h.set b (localBuffer r .u8 (xs.length+1) (x::xs))
  let g := a.set d (target r b xs.length)
  let before := g.set c v
  let m := before.set c (bound r d c)
  let z := m.set s (source r b c xs.length)
  have freeD : a.objects d = none :=
    (Heap.get_other h b d _ (by simp [b,d])).trans (space _ (by omega))
  have freeC : g.objects c = none := by
    simp only [g,a,Heap.get_other _ d c _ (by simp [c,d]),Heap.get_other _ b c _ (by simp [c,b])]
    exact space _ (by omega)
  have freeS : m.objects s = none := by
    simp only [m,before,g,a,Heap.get_other _ c s _ (by simp [c,s]),
      Heap.get_other _ d s _ (by simp [d,s]),Heap.get_other _ b s _ (by simp [b,s])]
    exact space _ (by omega)
  have kept : Preserved h z := by
    intro i live
    have ne : ∀ j ≥ n, i ≠ ObjectId.mk j := by
      intro j large eq
      exact live (eq.symm ▸ space j large)
    simp only [z,m,before,g,a,s,c,d,b,Heap.get_other _ _ _ _ (ne n (by omega)),
      Heap.get_other _ _ _ _ (ne (n+1) (by omega)),Heap.get_other _ _ _ _ (ne (n+2) (by omega)),
      Heap.get_other _ _ _ _ (ne (n+3) (by omega))]
  have setup : Setup r z s d b c x xs := by
    refine ⟨kept.object standard,?_,Heap.get_set ..,?_,?_,small⟩
    · exact (Heap.get_other m s c _ (by simp [c,s])).trans (Heap.get_set ..)
    · simp only [z,m,before,g,Heap.get_other _ s d _ (by simp [s,d]),
        Heap.get_other _ c d _ (by simp [c,d]),Heap.get_set]
    · simp only [z,m,before,g,a,Heap.get_other _ s b _ (by simp [s,b]),
        Heap.get_other _ c b _ (by simp [c,b]),Heap.get_other _ d b _ (by simp [d,b]),Heap.get_set]
  obtain ⟨final,go,stack,bytes,rest⟩ := public_slice (base := base) (opts := opts) (host := host)
    (policy := policy) (kept.typed standard arr ins) setup
  refine ⟨final,?_,stack,bytes,(rest d (by simp [d,b])).trans setup.output,?_⟩
  · exact .step (.alloc (space n (by omega))) (.step (.alloc freeD) (.step (.alloc freeC)
      (.step (.write (Heap.get_set ..)) (.step (.alloc freeS) go))))
  · intro i live
    exact (rest i (by rintro rfl; exact live (space _ (by omega)))).trans (kept i live)

end Ecma262.Runtime.TypedCopy.Overlap
