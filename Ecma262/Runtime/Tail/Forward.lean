module

public import Ecma262.Runtime.Tail.Query

@[expose] public section

namespace Ecma262.Runtime.Tail
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {parent : Option NT} {x y : Node} {i : Nat} {path : List Nat} {seed : Bool}

/-- Local propagation supplies a fresh flag at each body. Away from
a body entrance the conjunction is exactly the one in compileNode. -/
def advance (parent : Option NT) (x : Node) (i : Nat) (seed : Bool) :=
  (if bodySite x then permits parent x else seed) &&
    x.symbol.any fun nt => child nt x.children i

def forward (parent : Option NT) (x : Node) (seed : Bool) : List Nat → Bool
  | [] => seed && invokes x
  | i::rest =>
    match x.children[i]? with
    | none => false
    | some y => forward x.symbol y (advance parent x i seed) rest

def selected (parent : Option NT) (x : Node) (seed : Bool) (path : List Nat) :=
  match nearest parent x path with
  | none => seed && hasCallInTailPosition x path
  | some site => site.hasTailCall

theorem forward_eq (parent : Option NT) (x : Node) (seed : Bool) (path : List Nat) :
    forward parent x seed path = selected parent x seed path := by
  induction path generalizing parent x seed with
  | nil => rfl
  | cons i path ih =>
    unfold selected
    cases found : x.children[i]? with
    | none => simp [nearest,forward,hasCallInTailPosition,found]
    | some y =>
      simp only [forward,nearest,found,Bind.bind,Option.bind]
      rw [ih]
      unfold selected
      cases inner : nearest x.symbol y path with
      | some site => rfl
      | none =>
        simp only [advance,Site.hasTailCall,hasCallInTailPosition,found]
        cases inside : bodySite x <;> cases sym : x.symbol <;>
          simp [sym,hasCallInTailPosition,found,Option.any,Bool.and_assoc]

theorem isInTailPosition_iff (origin : StrictOrigin) (root : Node) (path : List Nat) :
    isInTailPosition origin root path = true ↔
    isStrict origin root path = some true ∧ forward none root false path = true := by
  rw [forward_eq]
  simp only [isInTailPosition,selected,Bool.and_eq_true_iff,beq_iff_eq]
  cases nearest none root path <;> simp [Option.any]

theorem propagated (nt : NT) (ts : Stream) (ρ : Env) (xs : List Node)
    (outside : bodySite (.production nt ts ρ xs) = false)
    (atChild : xs[i]? = some y) :
    forward parent (.production nt ts ρ xs) seed (i::path) =
      forward (some nt) y (seed && child nt xs i) path := by
  rw [forward,advance,outside]
  simp [Node.children,Node.symbol,atChild,Option.any]

theorem nearer (hit : x.children[i]? = some y) (site : Site)
    (found : nearest x.symbol y path = some site) :
    nearest parent x (i::path) = some site := by
  simp [nearest,hit,found]

theorem masked (hit : x.children[i]? = some y) (site : Site)
    (found : nearest x.symbol y path = some site)
    (off : permits site.parent site.body = false) :
    forward parent x seed (i::path) = false := by
  rw [forward_eq,selected,nearer hit site found]
  simp [Site.hasTailCall,off]

end Ecma262.Runtime.Tail
