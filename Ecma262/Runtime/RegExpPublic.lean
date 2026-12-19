module

public import Ecma262.Runtime.RegExpPublic.Installation
public import Ecma262.Runtime.RegExpSplitAudit.Installation

@[expose] public section

namespace Ecma262.Runtime.RegExpPublic
open StandardObjects WeakConstructors
variable {r : Realm} {h : Heap}

theorem Installed.split (installed : Installed r h) : RegExpSplitAudit.Installed r h := by
  obtain ⟨fn,desc,code⟩ := installed.members .split rfl
  obtain ⟨p,present,ordinary,typed,_⟩ := installed.prototype
  simp only [own,show Member.split.target r = r.regExpProto from rfl,present,Option.bind_some] at desc
  exact ⟨fn,⟨p,present,ordinary,typed,desc⟩,code⟩

theorem Installed.next (installed : Installed r h) :
    ∃ fn, own h r.regExpStringIteratorProto (key "next") = some (Attributes.data {} (.object fn)) ∧
      PromiseAudit.Code r h fn (.regExpMethod .iteratorNext) := installed.method .next rfl

theorem Installed.species (installed : Installed r h) :
    ∃ fn, own h r.regExpConstructor (.sym r.speciesSymbol) =
      some ⟨.accessor (some fn) none,false,true⟩ ∧
      PromiseAudit.Code r h fn .species := installed.method .species rfl

theorem Installed.legacy (installed : Installed r h) (onMode : r.browser = true) :
    ∃ fn, Link r h .compile fn :=
  installed.members .compile (by simp [Member.active,onMode])

end Ecma262.Runtime.RegExpPublic
