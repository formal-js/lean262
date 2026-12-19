module

public import Ecma262.RegExp.CharSet

@[expose] public section

namespace Ecma262.RegExp.Executable

/-- A decision procedure for the original extensional set. A compiler
may also supply its exact singleton status to simplify range endpoints. -/
structure View {m : Mode} (s : CharSet m) where
  member : ∀ xs, Decidable (s.mem xs)
  unique : Option {v : Option m.Character // ∀ x, v = some x ↔ s = .singleton x} := none

end Ecma262.RegExp.Executable
