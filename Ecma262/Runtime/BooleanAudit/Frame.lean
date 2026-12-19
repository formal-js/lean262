module

public import Ecma262.Runtime.BooleanAudit.Dispatch

@[expose] public section

namespace Ecma262.Runtime.BooleanAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r initial : Realm} {h mid final : Heap} {o p fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {b : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

open FundamentalConstructors (booleanHeap)
variable {op : Op} {other : Realm} {c : Cell}

/-- Extending the heap with fresh objects preserves the entire Boolean
installation, including the constructor and its global binding. -/
theorem Installed.preserved (ins : Installed r h)
    (keep : ∀ {id : ObjectId} {c : Cell}, h.objects id = some c → final.objects id = some c) :
    Installed r final := by
  have prop {id k v} (old : own h id k = some v) : own final id k = some v := by
    unfold own at *
    cases live : h.objects id with
    | none => simp [live] at old
    | some c => rw [keep live]; rw [live] at old; exact old
  refine ⟨?_,?_,?_⟩
  · obtain ⟨c,seen,realm,code,a,b,d,e,f,g,i,j,l,m⟩ := ins.ctor.present
    exact ⟨c,keep seen,realm,code,a,b,d,e,f,g,i,j,prop l,prop m⟩
  · obtain ⟨c,seen,shape⟩ := ins.prototype
    exact ⟨c,keep seen,shape⟩
  · intro op
    obtain ⟨fn,seen,entry,c,live,extra⟩ := ins.methods op
    obtain ⟨f,found,rest⟩ := entry.live
    exact ⟨fn,prop seen,⟨f,keep found,rest⟩,c,keep live,extra⟩

theorem Installed.boxed (ins : Installed r h) (free : h.objects o = none)
    (proto : ObjectId) (b : Bool) : Installed r (booleanHeap h o proto b) := by
  apply ins.preserved
  intro id c live
  have ne : id ≠ o := by rintro rfl; rw [live] at free; contradiction
  simp only [booleanHeap,Heap.get_other _ _ _ _ ne,live]

theorem primitive (ins : Installed r h) (op : Op) (b : Bool) (args : List Value) :
    Runs dispatch h (publicCall r op (.boolean b) args) h (.ok (op.result b)) :=
  success ins rfl

theorem foreign_prototype (ins : Installed r h) (source : Installed other h)
    (op : Op) (args : List Value) :
    Runs dispatch h (publicCall r op (.object other.booleanProto) args) h
      (.ok (op.result false)) := by
  obtain ⟨_,live,_,_,brand,_⟩ := source.prototype
  exact success ins (branded live brand)

theorem inherited_only (ins : Installed r h)
    (live : h.objects o = some {base := Ordinary.create (some other.booleanProto)})
    (op : Op) (free : h.objects err = none) :
    Runs dispatch h (publicCall r op (.object o) args) (withError r h err)
      (.error (.thrown (.object err))) :=
  rejection ins (object live) free

theorem borrowed_box (ins : Installed r h) (live : h.objects o = some c)
    (brand : c.primitive = some (.boolean b)) :
    Runs dispatch h (publicCall r .valueOf (.object o) args) h (.ok (.boolean b)) ∧
    Runs dispatch h (publicCall r .toString (.object o) args) h
      (.ok (.string (if b then lit "true" else lit "false"))) :=
  ⟨success ins (branded live brand),success ins (branded live brand)⟩

end Ecma262.Runtime.BooleanAudit
