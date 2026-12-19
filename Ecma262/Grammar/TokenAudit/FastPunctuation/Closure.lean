module

public import Ecma262.Grammar.TokenAudit.FastPunctuation.Guards

@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastPunctuation
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def excluded (g : Goal) := Question.excluded.filter fun n =>
  match n with
  | .DivPunctuator | .RightBracePunctuator => false
  | .RegularExpressionLiteral => !(div g)
  | .TemplateSubstitutionTail | .TemplateMiddle | .TemplateTail => !(brace g)
  | _ => true

def ban (g : Goal) (text : List Nat) (more : List Atom) : Bool :=
  match text with
  | [] => false
  | x::xs => !heads.contains x || comments.contains (x::xs) ||
      (x == 47 && !div g) || (x == 125 && !brace g) ||
      (x::xs == [46] && digitHead more)

/-- Check these two Unicode classes just once, independently of each
combination of goal and grammar configuration. -/
def classBlocked : Class → Bool
  | .space | .idStart => true
  | _ => false

theorem excludes_class {k : Class} (h : classBlocked k) :
    (heads.all fun n => !k.accepts (Fin.ofNat _ n)) = true := by
  cases k <;> first | contradiction | decide +kernel

def blocked (g : Goal) : List Atom → Bool
  | .chars text :: more => ban g text more
  | .char k :: _ => classBlocked k
  | .call nt _ :: _ => (excluded g).contains nt
  | .opt (.call nt _) :: rest => (excluded g).contains nt && blocked g rest
  | _ => false

def closed (c : Config) (g : Goal) := (excluded g).all fun nt =>
  (productions c nt).all fun r => blocked g r.rhs

theorem closure (c : Config) (g : Goal) : closed c g = true := by
  rcases c with ⟨_|_,_|_,s,u,n,k⟩ <;> cases g <;> rfl

end Ecma262.Grammar.TokenAudit.FastPunctuation
