module

public import Ecma262.Bytes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime
open Memory (Bytes)

namespace LocalBytes

def encode (xs : Bytes) := (xs.map UInt8.ofFin).toByteArray
def decode (buf : ByteArray) : Bytes := buf.data.toList.map UInt8.toFin

@[simp] theorem decode_encode (xs : Bytes) : decode (encode xs) = xs := by
  simp [decode,encode,List.map_map,Function.comp_def]

@[simp] theorem count (b : ByteArray) : (decode b).length = b.size := by
  simp [decode]

theorem slice_exact (b : ByteArray) (i n : Nat) :
    decode (b.extract i (i+n)) = ((decode b).drop i).take n := by
  simp [decode,ByteArray.data_extract,Array.toList_extract,List.extract,List.map_drop,List.map_take]

theorem copy_exact (b : ByteArray) (i : Nat) (xs : Bytes) :
    decode ((encode xs).copySlice 0 b i xs.length) =
      (decode b).take i ++ xs ++ (decode b).drop (i + xs.length) := by
  have size : (encode xs).size = xs.length := by simp [encode]
  rw [ByteArray.copySlice_eq_append,ByteArray.size_data,ByteArray.size_data,size,
    Nat.sub_zero,Nat.min_self,Nat.zero_add]
  have last : decode (b.extract (i+xs.length) b.size) = (decode b).drop (i+xs.length) := by
    simp only [decode,ByteArray.data_extract,Array.toList_extract,List.extract,List.map_take,
      List.map_drop]
    apply List.take_of_length_le
    simp
  have start : decode (b.extract 0 i) = (decode b).take i := by simpa using slice_exact b 0 i
  have mid : decode ((encode xs).extract 0 xs.length) = xs := by
    rw [← size,ByteArray.extract_zero_size,decode_encode]
  have append (a d : ByteArray) : decode (a ++ d) = decode a ++ decode d := by
    simp only [decode,ByteArray.toList_data_append,List.map_append]
  rw [append,append,start,mid,last]

inductive Backing where
  | raw (xs : Bytes)
  | packed (b : ByteArray)

def Backing.view : Backing → Bytes
  | .raw xs => xs
  | .packed b => decode b

def Backing.data : Backing → ByteArray
  | .raw xs => encode xs
  | .packed b => b

theorem Backing.exact (b : Backing) : decode b.data = b.view := by
  cases b <;> simp [data,view]

end LocalBytes

/-- A local data block is determined by every byte in order. Packing never
changes the shared block model or the identities of its memory events. -/
def LocalBytes := Quot (fun a b : LocalBytes.Backing => a.view = b.view)

namespace LocalBytes

def view : LocalBytes → Bytes := Quot.lift Backing.view (fun _ _ h => h)
def load (xs : Bytes) : LocalBytes := Quot.mk _ (.raw xs)
def store (b : ByteArray) : LocalBytes := Quot.mk _ (.packed b)

theorem ext {x y : LocalBytes} (h : x.view = y.view) : x = y := by
  induction x using Quot.inductionOn
  induction y using Quot.inductionOn
  exact Quot.sound h

theorem view_load (xs : Bytes) : (load xs).view = xs := rfl
theorem load_view (s : LocalBytes) : load s.view = s := ext rfl

instance : DecidableEq LocalBytes :=
  fun a b => decidable_of_iff (a.view = b.view) ⟨ext,fun e => congrArg view e⟩

def pack (xs : Bytes) : LocalBytes := store (encode xs)
@[csimp] theorem load_eq : load = pack := by
  funext xs
  exact ext (decode_encode xs).symm

theorem represented (s : LocalBytes) : ∃ xs, s = load xs := ⟨s.view,(load_view s).symm⟩

def length (s : LocalBytes) : Nat := s.view.length
def slice (s : LocalBytes) (i n : Nat) : Bytes := (s.view.drop i).take n
def replace (s : LocalBytes) (i : Nat) (xs : Bytes) : LocalBytes :=
  load (s.view.take i ++ xs ++ s.view.drop (i+xs.length))

private def use (f : ByteArray → α) (spec : Bytes → α)
    (agree : ∀ b, f b = spec (decode b)) : LocalBytes → α :=
  Quot.lift (fun r : Backing => f r.data) (by
    intro a b h
    change a.view = b.view at h
    rw [agree,agree,a.exact,b.exact,h])

private theorem use_eq (f : ByteArray → α) (spec : Bytes → α)
    (agree : ∀ b, f b = spec (decode b)) (s : LocalBytes) :
    use f spec agree s = spec s.view := by
  induction s using Quot.inductionOn with
  | _ r =>
    change f r.data = spec r.view
    rw [agree,r.exact]

private def sizeOfBlock := use ByteArray.size List.length (fun b => (count b).symm)
private def extract (s : LocalBytes) (i n : Nat) :=
  use (fun b => decode (b.extract i (i+n))) (fun xs => (xs.drop i).take n)
    (fun b => slice_exact b i n) s

private def copy (s : LocalBytes) (i : Nat) (xs : Bytes) :=
  use (fun b => store ((encode xs).copySlice 0 b i xs.length))
    (fun ys => load (ys.take i ++ xs ++ ys.drop (i+xs.length)))
    (fun b => ext (copy_exact b i xs)) s

@[csimp] theorem length_eq : length = sizeOfBlock := by
  funext s
  simp only [sizeOfBlock,use_eq,length]

@[csimp] theorem slice_eq : slice = extract := by
  funext s i n
  simp only [extract,use_eq,slice]

@[csimp] theorem replace_eq : replace = copy := by
  funext s i xs
  simp only [copy,use_eq,replace]

end LocalBytes
end Ecma262.Runtime
