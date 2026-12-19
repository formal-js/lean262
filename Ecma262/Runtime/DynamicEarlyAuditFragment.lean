module

public import Ecma262.Runtime.DynamicEarlyAuditDetach
public import Ecma262.Runtime.SourceAgreement.Theorem

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Delimiter
open Grammar LexicalAudit SourceAgreement SourceAgreement.Localization

/-- Once a fragment's syntactic stream is known, its separate parse
agrees even on every supplemental production and lexical subtree. -/
theorem same_fragment (syn : syntactic nt = true)
    (internal : Reachable.external nt = false)
    (lic : Licensed c nt (bindArgs c (fun _ => false) args) tokens (t :: suffix) children)
    (close : Closing t)
    (nested : FullyRefines c (.production nt tokens (bindArgs c (fun _ => false) args) children) x)
    (p : Parse c nt args tokens) (separate : FullyRefines c (root p) y) : x = y := by
  obtain ⟨q,eq⟩ := standalone syn lic close
  rw [←eq,Internal.roots fixed syn internal q p] at nested
  exact refinement_unique nested separate (spanned_root p) (Internal.covers fixed)

end Ecma262.Runtime.DynamicEarlyAudit.Delimiter
