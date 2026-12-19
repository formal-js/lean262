module

public import Ecma262.Grammar.ASI.Prefix

@[expose] public section

namespace Ecma262.Grammar.ASI.TemplateContext

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Outside these two nonterminals the grammar cannot enter a
template continuation without first consuming a TemplateHead. -/
def exteriorNT (nt : NT) : Bool := nt != .TemplateSpans && nt != .TemplateMiddleList

def exteriorAtom : Atom → Bool
  | .token nt _ => nt != .TemplateMiddle && nt != .TemplateTail
  | .call nt _ => exteriorNT nt
  | .opt a => exteriorAtom a
  | _ => true

def opensTemplate : Atom → Bool
  | .token nt _ => nt == .TemplateHead
  | _ => false

def exterior : List Atom → Bool
  | [] => true
  | a::as => exteriorAtom a && (opensTemplate a || exterior as)

theorem exterior_rules (c : Config) (nt : NT) :
    (!exteriorNT nt || (productions c nt).all (fun r => exterior r.rhs)) = true := by
  cases nt <;> first | rfl | (rcases c with ⟨_|_,_|_,_|_,_|_,_,_⟩ <;> rfl)

theorem exterior_sub (mem : r ∈ productions c nt) (out : exteriorNT nt) :
    exterior r.rhs := by
  have ok := exterior_rules c nt
  rw [out] at ok
  exact List.all_eq_true.mp ok _ mem

end Ecma262.Grammar.ASI.TemplateContext
