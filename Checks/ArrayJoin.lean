import Ecma262.Runtime.ArrayJoin

namespace Ecma262.Runtime.ArrayJoin
open ReferenceRecords StandardConstructors.Generic Flatten
set_option maxRecDepth 8192

variable {δ : Dispatch} {r base : Realm} {h z : Heap} {o : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch base opts host policy

example (sep : JSString) (name : Option Key) (args : List Value) :
    Runs δ h (ArrayFn.joinIndexedProperties r o 0 sep name args) z out ↔
      z = h ∧ out = .ok JSString.empty := by
  change run δ _ _ _ _ ↔ _
  rw [run_indexed,walk,success]

example (k : Key) (args : List Value) :
    field δ r (some k) args .null = success JSString.empty ∧
    field δ r (some k) args .undefined = success JSString.empty :=
  ⟨nullish (.inr rfl),nullish (.inl rfl)⟩

example (s : SymbolId) (found : h.objects o = some (sized 0 true)) :
    Runs dispatch h (ArrayFn.join r (.object o) (.symbol s)) h (.error (.fault .typeError)) := by
  apply zero_symbol (o := o)
  rw [← ArrayPublic.run_receiver]
  exact (snapshot found (by decide)).run

example (ins : Installed r h) (found : h.objects o = some (sized 3 true)) :
    Runs dispatch h (publicCall r (lit "join") (.object o) [.string (lit ",")]) h
      (.ok (.string (lit ",,"))) := by
  rw [public_sparse_join ins found (by decide)]
  exact ⟨rfl,lit ",,",rfl,rfl⟩

example (ins : Installed r h) (found : h.objects o = some (sized 2 false))
    (x y : Value) :
    Runs dispatch h (publicCall r (lit "toLocaleString") (.object o) [x,y]) h
      (.ok (.string r.localizedListSeparator)) := by
  rw [public_sparse_locale ins found (by decide)]
  exact ⟨rfl,r.localizedListSeparator,by simp,rfl⟩

/-- Lone surrogates are preserved at the code-unit level on both sides
of an empty field. -/
example : requiredUnits (lit ",") 0
    [⟨[0xD800],by decide⟩,JSString.empty,⟨[0xDC00],by decide⟩] none =
    [0xD800,44,44,0xDC00] := rfl

example (e : Abrupt) :
    requiredUnits (lit ",") 0 [JSString.empty,JSString.empty] (some e) = [44,44] := rfl

example (ins : Installed r h) (fresh : h.objects o = none) :
    ∃ new, Runs dispatch new (publicCall r (lit "toString") (.object o) []) new
      (.ok (.boolean false)) := by
  obtain ⟨_,_,run⟩ := non_string (base := base) (opts := opts) (host := host)
    (policy := policy) ins fresh []
  exact ⟨_,run⟩

end Ecma262.Runtime.ArrayJoin
