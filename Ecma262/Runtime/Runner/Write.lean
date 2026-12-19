module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime.Runner

/-- The detachment counts after a write, as a structure field. A function
result could be eta-expanded into a closure that keeps the old cell alive
and decides on every later query. A structure is built at write time. -/
structure Counts where
  get : ObjectId → Nat

/-- Decide at write time whether the write detaches a buffer. The reference
definition compares the old and new cells on every later query, which keeps
the old cell alive. Here only the decision is kept. -/
def detach (counts : ObjectId → Nat) (o : ObjectId) (old : Option Cell) (c : Cell) : Counts :=
  if (old.bind Cell.buffer).any (fun b => !b.detached) && !(c.buffer.any (fun b => !b.detached)) then
    ⟨fun i => if i = o then counts i + 1 else counts i⟩
  else ⟨counts⟩

/-- The started for-in guards are a finite list, so Heap.set already
decides each of them during the write. Only the detachment count differs. -/
def write (h : Heap) (o : ObjectId) (c : Cell) : Heap :=
  {h with
   objects := fun j => if j = o then some c else h.objects j
   detachments := (detach h.detachments o (h.objects o) c).get
   guards := Heap.writeGuards o (h.objects o) c.base h.guards}

@[csimp] theorem write_eq : @Heap.set = @write := by
  funext h o c
  unfold Heap.set write
  congr 1
  funext i
  unfold detach
  cases hb : (((h.objects o).bind Cell.buffer).any fun b => !b.detached) <;>
    cases hc : (c.buffer.any fun b => !b.detached) <;>
    by_cases eq : i = o <;> (try subst eq) <;> simp_all

end Ecma262.Runtime.Runner
