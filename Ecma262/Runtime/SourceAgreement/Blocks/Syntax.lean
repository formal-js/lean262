module

public import Ecma262.Runtime.SourceAgreement.Classification

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Blocks
open Grammar

/-- This fragment includes empty scripts and modules and arbitrarily
nested block statements, with any number of empty statements, comments
and line breaks. All conditions refer to the actual original tokens. -/
def punctuation (ts : Stream) :=
  ∀ t ∈ ts, t.text = [123] ∨ t.text = [125] ∨ t.text = [59]

/-- The order mirrors the left recursion of StatementList. -/
inductive Sequence where
  | nil
  | semi (previous : Sequence)
  | block (previous inner : Sequence)

namespace Sequence

/-- The reverse encoding starts each block with its closing brace.
Each list ends either at EOF or immediately before its opening brace. -/
def code : Sequence → List Nat
  | .nil => []
  | .semi p => 59 :: p.code
  | .block p x => 125 :: (x.code ++ 123 :: p.code)

private def Boundary (ts : List Nat) := ts = [] ∨ ∃ rest, ts = 123 :: rest

private theorem cut (x y : Sequence) (a b : List Nat)
    (left : Boundary a) (right : Boundary b) (h : x.code ++ a = y.code ++ b) :
    x = y ∧ a = b := by
  induction x generalizing y a b with
  | nil =>
    cases y with
    | nil => simpa [code] using h
    | semi | block =>
      rcases left with rfl|⟨_,rfl⟩ <;> simp [code] at h
  | semi x ih =>
    cases y with
    | nil => rcases right with rfl|⟨_,rfl⟩ <;> simp [code] at h
    | block => simp [code] at h
    | semi y =>
      obtain ⟨rfl,rfl⟩ := ih y a b left right (List.cons.inj h).2
      exact ⟨rfl,rfl⟩
  | block prev inner first last =>
    cases y with
    | nil => rcases right with rfl|⟨_,rfl⟩ <;> simp [code] at h
    | semi => simp [code] at h
    | block p y =>
      simp only [code,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at h
      obtain ⟨rfl,more⟩ := last y _ _ (.inr ⟨_,rfl⟩) (.inr ⟨_,rfl⟩) h
      obtain ⟨rfl,rfl⟩ := first p a b left right (List.cons.inj more).2
      exact ⟨rfl,rfl⟩

theorem injective {x y : Sequence} (eq : x.code = y.code) : x = y :=
  (cut x y [] [] (.inl rfl) (.inl rfl) (by rw [eq])).1

def params (await : Bool) : List Param := if await then [.Await] else []

def branch (nt : NT) (await : Bool) (children : List Shape) : Shape :=
  .production nt (params await) children

def item (module : Bool) (await : Bool) (child : Shape) : Shape :=
  let s := branch .StatementListItem await [branch .Statement await [child]]
  if module then .production .ModuleItem [] [s] else s

def listNode (module : Bool) (await : Bool) (xs : List Shape) : Shape :=
  if module then .production .ModuleItemList [] xs else branch .StatementList await xs

def append (module : Bool) (await : Bool) (previous : List Shape) (child : Shape) :=
  [listNode module await (previous ++ [item module await child])]

def empty : Shape := .production .EmptyStatement [] [.terminal 1]

def group (await : Bool) (inside : List Shape) : Shape :=
  branch .BlockStatement await [branch .Block await
    (.terminal 1 :: inside ++ [.terminal 1])]

/-- A sequence determines its entire production hierarchy. The top level
of a Module has the additional ModuleItem wrapper, and a block's body
always uses a StatementList. -/
def render (module await : Bool) : Sequence → List Shape
  | .nil => []
  | .semi p => append module await (render module await p) empty
  | .block p x => append module await (render module await p) (group await (render false await x))

def contents (module await : Bool) (s : Sequence) : List Shape :=
  match render module await s with
  | [] => []
  | body => [.production (if module then .ModuleBody else .ScriptBody) [] body]

theorem nonempty (h : s ≠ Sequence.nil) : render m a s ≠ [] := by
  cases s <;> simp_all [render,append]

end Sequence
end Ecma262.Runtime.SourceAgreement.Blocks
