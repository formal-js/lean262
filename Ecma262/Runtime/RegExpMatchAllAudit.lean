module

public import Ecma262.Runtime.RegExpMatchAllAudit.Alias
public import Ecma262.Runtime.RegExpMatchAllAudit.Reentry

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit
open ReferenceRecords RegExpReplaceAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

/-- The write for an empty match is based on a fresh ToLength *after*
converting the match text. The increment is two exactly at the start of
a surrogate pair in Unicode mode. Even a write of 2^53 is exact. -/
theorem observe_ok {δ : Dispatch} {r : Realm} {h f : Heap} {m : ObjectId} {it : RegExpIterator} :
    observeMatch δ r it m h f (.ok ()) ↔
      ∃ mid text, matchText δ r m h mid (.ok text) ∧
      (if text.val = [] then
        ∃ before i, readLength δ r it.matcher (key "lastIndex") mid before (.ok i) ∧
          let j := if it.fullUnicode && pairAt it.string i then i+2 else i+1
          i < j ∧ j ≤ 2^53 ∧ Index.At (.ofInt j) j ∧
            writeIndex δ it.matcher (.ofInt j) before f (.ok ())
       else f = mid) := by
  rw [observeMatch,followed_ok]
  apply exists_congr; intro mid
  apply exists_congr; intro text
  apply and_congr_right; intro _
  unfold advanceIfEmpty
  split
  · rw [followed_ok]
    constructor
    · rintro ⟨_,_,read,write⟩
      obtain ⟨lt,le,exactN⟩ := advanced_index (s := it.string) (unicode := it.fullUnicode) read
      simp only [advance] at lt le exactN write
      exact ⟨_,_,read,lt,le,exactN,write⟩
    · rintro ⟨_,_,read,_,_,_,write⟩
      exact ⟨_,_,read,by rw [advance];exact write⟩
  · simp only [success,and_true]

end Ecma262.Runtime.RegExpMatchAllAudit
