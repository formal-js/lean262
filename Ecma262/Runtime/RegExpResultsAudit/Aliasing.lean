module

public import Ecma262.Runtime.RegExpResultsAudit.Layout

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpResultsAudit
open RegExp (MatchRecord MatchResult)
open RegExpInstances (OrdinaryMethods)
open DestructuringAudit.Fresh (Ready data)
open PatternAudit.Output (put)
open TemplateAudit (Arrays Exact)
open RegExpResults
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj arr id fn : ObjectId} {c : Cell}
    {root h mid f : Heap} {s : JSString} {v : Value} {n i j t : Nat}
    {groups : Option ObjectId} {has : Bool} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

open ContainerIterators (pairCell)
variable {g p parent : ObjectId} {rs : List Row} {row : Row} {nm : JSString}
    {m : MatchRecord} {cap : Capture} {done : Unit} {name : Name}

def Own (h : Heap) (o : ObjectId) (k : Key) (v : Value) :=
  ∃ c, h.objects o = some c ∧ c.base.own k = some (data v)

theorem stored (write : store obj k v h f done) : Own f obj k v := by
  obtain ⟨c,_,rfl⟩ := write
  exact ⟨_,Heap.get_set ..,by simp [put,Ordinary.put]⟩

theorem Own.more (a : Own h obj k v) (kept : Keeps h f) : Own f obj k v :=
  let ⟨_,live,eq⟩ := a
  ⟨_,kept live,eq⟩

theorem Own.store {key : Key} {val : Value}
    (a : Own h obj k v) (op : RegExpResultsAudit.store arr key val h f done)
    (diff : obj = arr → k ≠ key) : Own f obj k v := by
  obtain ⟨old,live,rfl⟩ := op
  obtain ⟨c,found,eq⟩ := a
  by_cases same : obj = arr
  · subst arr;cases live.symm.trans found
    exact ⟨_,Heap.get_set ..,by simpa [put,Ordinary.put,diff rfl] using eq⟩
  · exact ⟨_,(Heap.get_other _ _ _ _ same).trans found,eq⟩

theorem store_live (op : store arr k v h f done) (live : h.objects obj = some c) (diff : obj ≠ arr) :
    f.objects obj = some c := by
  obtain ⟨_,_,rfl⟩ := op
  exact (Heap.get_other _ _ _ _ diff).trans live

theorem emit_live (op : emit arr (some g) i name v h f done) (live : h.objects obj = some c)
    (diff : obj ≠ arr) (other : obj ≠ g) : f.objects obj = some c := by
  cases name with
  | none =>
    obtain ⟨_,_,⟨rfl,_⟩,write⟩ := op
    exact store_live write live diff
  | some x =>
    obtain ⟨_,_,⟨_,_,⟨rfl,_⟩,write⟩,last⟩ := op
    exact store_live (k := .str x) (arr := g) (done := ()) last (store_live write live diff) other

theorem Own.emit {val : Value} (own : Own h obj k v)
    (op : RegExpResultsAudit.emit arr (some g) i name val h f done)
    (idx : obj = arr → Ordinary.arrayIndex k ≠ some i)
    (group : obj = g → ∀ x, name = some x → k ≠ .str x) : Own f obj k v := by
  cases name with
  | none =>
    obtain ⟨_,_,⟨rfl,key⟩,write⟩ := op
    exact own.store write (fun eq e => idx eq (e.symm ▸ key))
  | some x =>
    obtain ⟨_,_,⟨_,_,⟨rfl,key⟩,write⟩,last⟩ := op
    exact (own.store write (fun eq e => idx eq (e.symm ▸ key))).store
      (arr := g) (key := .str x) (val := val) (done := ()) last (fun eq => group eq x rfl)

theorem offset_keeps (pair : offset r cap h f v) : Keeps h f := by
  cases cap with
  | none => obtain ⟨rfl,rfl⟩ := pair;exact Keeps.refl
  | some m =>
    obtain ⟨a,free,rfl,rfl⟩ := pair
    exact Keeps.update (Keeps.update (Keeps.refl.update free _) free _) free _

/-- Both access paths identify the *same* cell, including for an empty
participating capture. Undefined is handled by the separate offset branch. -/
structure Alias (r : Realm) (h : Heap) (arr g : ObjectId) (j : Nat) (nm : JSString)
    (m : MatchRecord) (p : ObjectId) : Prop where
  numeric : ∃ k, Ordinary.arrayIndex k = some j ∧ Own h arr k (.object p)
  named : Own h g (.str nm) (.object p)
  pair : h.objects p = some (pairCell r (.number (.ofInt m.start)) (.number (.ofInt m.stop)))
  apart : p ≠ arr ∧ p ≠ g

theorem Alias.preserved (a : Alias r h arr g j nm m p) (sep : arr ≠ g)
    (op : offsets r arr (some g) i rs h f id)
    (later : j < i) (absent : ∀ row ∈ rs, row.selected ≠ some nm) : Alias r f arr g j nm m p := by
  induction rs generalizing i h with
  | nil => obtain ⟨rfl,rfl⟩ := op;exact a
  | cons x xs ih =>
    obtain ⟨z,v,make,y,_,write,tail⟩ := op
    have keep : Keeps h z := offset_keeps make
    obtain ⟨k,index,own⟩ := a.numeric
    obtain ⟨notHere,notLater⟩ := List.forall_mem_cons.mp absent
    apply ih _ tail (by omega) notLater
    refine ⟨⟨_,index,(own.more keep).emit write ?_ (fun e => (sep e).elim)⟩,
      (a.named.more keep).emit write (by exact fun e => (sep e.symm).elim) ?_,
      emit_live write (keep a.pair) a.apart.1 a.apart.2,a.apart⟩
    · intro _ eq
      cases index.symm.trans eq
      omega
    · intro _ name eq diff
      cases diff
      exact notHere eq

theorem Legal.absent {seen : List JSString} (legal : Legal s has seen rs) (past : nm ∈ seen) :
    ∀ x ∈ rs, x.selected ≠ some nm := by
  induction legal with
  | nil => simp
  | @cons x xs before _ eq _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih ?_⟩
    · intro got
      rw [got] at eq
      cases nm' : x.name with
      | none => simp [nm',selectGroup] at eq
      | some y =>
        by_cases mem : y ∈ before
        · cases e : x.capture <;> simp [nm',e,selectGroup,mem,guard] at eq <;> contradiction
        · simp [nm',selectGroup,mem] at eq
          cases eq.2
          contradiction
    · unfold step
      split <;> simp [past]

structure Handles (h : Heap) (arr g : ObjectId) : Prop where
  sep : arr ≠ g
  array : ∃ c, h.objects arr = some c
  groups : ∃ c, h.objects g = some c

theorem Handles.after (live : Handles h arr g)
    (op : emit arr (some g) i name v h f done) : Handles f arr g := by
  cases name with
  | none =>
    obtain ⟨_,_,⟨rfl,_⟩,write⟩ := op
    obtain ⟨_,found⟩ := live.groups
    exact ⟨live.sep,let ⟨_,here,_⟩ := stored write; ⟨_,here⟩,_,store_live write found live.sep.symm⟩
  | some x =>
    obtain ⟨_,_,⟨_,_,⟨rfl,_⟩,write⟩,last⟩ := op
    simp only [named] at last
    obtain ⟨_,here,_⟩ := stored write
    obtain ⟨_,there,_⟩ := stored last
    exact ⟨live.sep,⟨_,store_live last here live.sep⟩,_,there⟩

theorem Handles.more (live : Handles h arr g) (kept : Keeps h f) : Handles f arr g :=
  ⟨live.sep,let ⟨_,found⟩ := live.array; ⟨_,kept found⟩,
    let ⟨_,found⟩ := live.groups; ⟨_,kept found⟩⟩

theorem offset_alias {seen : List JSString} (legal : Legal s has seen rs) (live : Handles h arr g)
    (op : offsets r arr (some g) i rs h f id)
    (atRow : rs[j]? = some row) (capt : row.capture = some m) (label : row.name = some nm)
    (old : h.objects parent = some c) (other : parent ≠ arr) (diff : parent ≠ g) :
    ∃ p, p ≠ parent ∧ Alias r f arr g (i+j) nm m p := by
  induction legal generalizing i j h with
  | nil => simp at atRow
  | @cons x xs before _ eq rest ih =>
    obtain ⟨z,v,make,y,w,write,tail⟩ := op
    cases j with
    | succ j =>
      have keeps : Keeps h z := offset_keeps make
      have now := emit_live write (keeps old) other diff
      rw [show i + (j + 1) = i+1+j by omega]
      exact ih ((live.more keeps).after write) tail (by simpa using atRow) now
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atRow
      subst x
      have absent : nm ∉ before := by
        intro bad
        simp [capt,label,selectGroup,bad,guard] at eq
        contradiction
      have chosen : row.selected = some nm := by
        simp [capt,label,selectGroup,absent] at eq
        exact eq.2.symm
      have later := rest.absent (nm := nm) (by simp [step,capt,label])
      rw [capt] at make
      rw [chosen] at write
      obtain ⟨p,free,rfl,rfl⟩ := make
      have away {o} (known : ∃ b, h.objects o = some b) : p ≠ o := by
        rintro rfl
        obtain ⟨_,e⟩ := known
        rw [free] at e
        contradiction
      have noA := away live.array
      have noG := away live.groups
      refine ⟨p,away ⟨_,old⟩,Alias.preserved ?_ live.sep tail (by omega) later⟩
      have pair := emit_live write (Heap.get_set ..) noA noG
      obtain ⟨u,_,⟨_,key,⟨rfl,idx⟩,set⟩,last⟩ := write
      simp only [named] at last
      exact ⟨⟨key,idx,(stored set).store last (fun e => (live.sep e).elim)⟩,
        stored last,pair,noA,noG⟩

theorem group_field (sep : arr ≠ g) (op : offsets r arr (some g) i rs h f id)
    (prop : Own h arr (key "groups") (.object g)) :
    id = arr ∧ Own f arr (key "groups") (.object g) := by
  induction rs generalizing i h with
  | nil => obtain ⟨rfl,rfl⟩ := op;exact ⟨rfl,prop⟩
  | cons x xs ih =>
    obtain ⟨z,v,make,y,_,write,tail⟩ := op
    exact ih tail ((prop.more (offset_keeps make)).emit write
      (fun _ => by rw [show Ordinary.arrayIndex (key "groups") = none by decide +kernel];simp)
      (fun e => (sep e).elim))

theorem indices_alias (legal : Legal s true [] rs)
    (range : j ≤ t ∧ t ≤ s.val.length) (op : indices r true j t rs h f id)
    (atRow : rs[i]? = some row) (capt : row.capture = some m) (label : row.name = some nm)
    (before : h.objects parent = some c) :
    ∃ g p, parent ≠ id ∧ parent ≠ g ∧ p ≠ parent ∧ Own f id (key "groups") (.object g) ∧
      Alias r f id g (i+1) nm m p := by
  obtain ⟨q,a,⟨fresh,rfl⟩,z,gs,⟨u,_,dict,y,_,write,rfl,rfl⟩,fill⟩ := op
  simp only [dictionaries,ite_true] at dict
  obtain ⟨_,g,⟨free,rfl⟩,rfl,rfl⟩ := dict
  have sep : a ≠ g := by
    rintro rfl
    rw [Heap.get_set] at free
    contradiction
  have other : parent ≠ a := by rintro rfl; rw [fresh] at before; contradiction
  have old := (Heap.get_other _ _ _ (ArrayInstances.initial r (rs.length+1)) other).trans before
  have diff : parent ≠ g := by rintro rfl;rw [old] at free;contradiction
  have saved := store_live write ((Heap.get_other _ _ _ blank diff).trans old) other
  have field : Own z a (key "groups") (.object g) := stored write
  obtain ⟨rfl,prop⟩ := group_field sep fill field
  have both : Handles z id g := ⟨sep,let ⟨_,live,_⟩ := field;⟨_,live⟩,
    _,store_live write (Heap.get_set ..) sep.symm⟩
  have all : Legal s true [] (whole j t :: rs) := by
    refine .cons ⟨?_,by intros;contradiction⟩ rfl legal
    intro x eq
    cases eq
    exact range
  obtain ⟨p,apart,alias⟩ := offset_alias all both fill
    (by simpa using atRow : (whole j t :: rs)[i+1]? = some row) capt label saved other diff
  rw [Nat.zero_add] at alias
  exact ⟨g,p,other,diff,apart,prop,alias⟩

private theorem strings_live (op : strings s arr groups i rs h f done) (before : h.objects arr = some c) :
    ∃ b, f.objects arr = some b := by
  induction rs generalizing i h c with
  | nil => obtain ⟨rfl,_⟩ := op;exact ⟨_,before⟩
  | cons x xs ih =>
    obtain ⟨z,_,write,tail⟩ := op
    cases eq : x.selected with
    | none =>
      rw [eq] at write
      obtain ⟨_,_,⟨rfl,_⟩,one⟩ := write
      obtain ⟨_,live,_⟩ := stored one
      exact ih tail live
    | some name =>
      rw [eq] at write
      obtain ⟨_,_,⟨_,_,⟨rfl,_⟩,one⟩,two⟩ := write
      obtain ⟨_,live,_⟩ := stored one
      cases groups with
      | none => contradiction
      | some g =>
        simp only [named] at two
        by_cases diff : arr = g
        · subst g; obtain ⟨_,next,_⟩ := stored two
          exact ih tail next
        · exact ih tail (store_live two live diff)

def NamedPair (r : Realm) (h : Heap) (parent : ObjectId) (i : Nat) (nm : JSString)
    (m : MatchRecord) :=
  ∃ arr g p, Own h parent (key "indices") (.object arr) ∧
    Own h arr (key "groups") (.object g) ∧ Alias r h arr g (i+1) nm m p

theorem named_pair (legal : Legal s true [] rs) (range : j ≤ t ∧ t ≤ s.val.length)
    (op : output r s j t rs true true h f parent)
    (atRow : rs[i]? = some row) (capt : row.capture = some m) (label : row.name = some nm) :
    NamedPair r f parent i nm m := by
  obtain ⟨_,a,_,_,_,_,_,_,_,_,_,_,_,g,⟨_,_,_,_,_,attached,rfl,rfl⟩,
    _,_,writes,_,ix,build,_,_,last,rfl,rfl⟩ := op
  obtain ⟨_,live,_⟩ := stored attached
  obtain ⟨_,present⟩ := strings_live writes live
  obtain ⟨groups,p,other,diff,sep,field,alias⟩ :=
    indices_alias legal range build atRow capt label present
  obtain ⟨k,idx,num⟩ := alias.numeric
  exact ⟨ix,groups,p,stored last,field.store last (fun eq => (other eq.symm).elim),
    ⟨_,idx,num.store last (fun eq => (other eq.symm).elim)⟩,
    alias.named.store last (fun eq => (diff eq.symm).elim),store_live last alias.pair sep,alias.apart⟩

end Ecma262.Runtime.RegExpResultsAudit
