import Ecma262.Runtime.LocalHistory

namespace Checks.LocalBytes
open Ecma262.Runtime

private def source := LocalBytes.load [0,1,2,3,4,5,6,7]
private def edits : List LocalBytes.Edit :=
  [⟨2,[255,128,1,2]⟩,⟨5,[0,3,4]⟩,⟨8,[]⟩,⟨0,[14,15,16]⟩]

#guard (source.applyEdits edits).view == [14,15,16,128,1,0,3,4]
#guard (source.applyEdits edits).slice 3 3 == [128,1,0]
#guard (source.applyEdits edits).slice 7 8 == [4]
#guard (source.applyEdits edits).slice 8 1 == []
#guard source.view == [0,1,2,3,4,5,6,7]

theorem writes (k : Nat) :
    (source.applyEdits edits).view[k]? = LocalBytes.observe k (source.view[k]?) edits :=
  (source.in_order edits (by decide)).2 k

end Checks.LocalBytes
