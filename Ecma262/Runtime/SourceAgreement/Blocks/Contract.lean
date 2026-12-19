module

public import Ecma262.Runtime.SourceAgreement.Blocks.First

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Blocks
open Grammar Sequence

inductive Leaf where
  | semi
  | block (inner : Sequence)

def Leaf.add : Leaf → Sequence → Sequence
  | .semi,p => .semi p
  | .block x,p => .block p x

def Leaf.render (a : Bool) : Leaf → Shape
  | .semi => empty
  | .block x => group a (Sequence.render false a x)

theorem Leaf.code (x : Leaf) : (x.add p).code = (x.add .nil).code ++ p.code := by
  cases x <;> simp [add,Sequence.code]

theorem Leaf.snoc (x : Leaf) :
    Sequence.render m a (x.add p) = append m a (Sequence.render m a p) (x.render a) := by
  cases x <;> rfl

def relevant : List NT :=
  [.EmptyStatement,.Block,.BlockStatement,.Statement,.StatementListItem,.StatementList,
    .ModuleItem,.ModuleItemList,.ScriptBody,.ModuleBody,.Script,.Module]

def nested : List NT := [.Block,.BlockStatement,.Statement,.StatementListItem,.StatementList]

def mode (a : Bool) : Env := fun p => if p = .Await then a else false

def expected (nt : NT) (a : Bool) := if nested.contains nt then mode a else mode false

def Reject (nt : NT) := nt ∈ excluded ∨ nt = .ExpressionStatement

def Term (w : List Nat) (n : Shape) (f : Leaf → Shape) :=
  ∃ x, w = (Leaf.add x .nil).code ∧ n = f x

def Series (w : List Nat) (n : Shape) (m a : Bool) :=
  ∃ x : Sequence, w = x.code ∧ x ≠ .nil ∧ render m a x = [n]

def BodyTree (w : List Nat) (n : Shape) (m : Bool) :=
  ∃ x : Sequence, w = x.code ∧ x ≠ .nil ∧
    n = .production (if m then .ModuleBody else .ScriptBody) [] (render m m x)

def Top (w : List Nat) (n : Shape) (m : Bool) :=
  ∃ x : Sequence, w = x.code ∧
    n = .production (if m then .Module else .Script) [] (contents m m x)

/-- Bottom-up contracts for the punctuation fragment. Text is recorded
in reverse order so each statement list is a self-delimiting code. -/
def Meaning (w : List Nat) (n : Shape) (a : Bool) : NT → Prop
  | .EmptyStatement => w = [59] ∧ n = empty
  | .Block => ∃ x : Sequence, w = 125 :: (x.code ++ [123]) ∧
      n = branch .Block a (.terminal 1 :: render false a x ++ [.terminal 1])
  | .BlockStatement => ∃ x : Sequence, w = 125 :: (x.code ++ [123]) ∧ n = group a (render false a x)
  | .Statement => Term w n (fun x => branch .Statement a [x.render a])
  | .StatementListItem => Term w n (fun x => item false a (x.render a))
  | .StatementList => Series w n false a
  | .ModuleItem => Term w n (fun x => item true true (x.render true))
  | .ModuleItemList => Series w n true true
  | .ScriptBody => BodyTree w n false
  | .ModuleBody => BodyTree w n true
  | .Script => Top w n false
  | .Module => Top w n true
  | _ => True

structure Contract (nt : NT) (env : Env) (w : List Nat) (n : Shape) : Prop where
  allowed : ¬Reject nt
  meaning : nt ∈ relevant → ∀ a, env = expected nt a → Meaning w n a nt

def used : Atom → Bool
  | .word .. | .call .. | .opt .. => true
  | _ => false

inductive Row (c : Config) (e : Env) : List Atom → List Nat → List Shape → Prop
  | nil : Row c e [] [] []
  | word (next : Row c e rest ws ns) :
      Row c e (.word text :: rest) (ws ++ text.reverse) (.terminal 1 :: ns)
  | call (result : Contract nt (bindArgs c e args) w n) (next : Row c e rest ws ns) :
      Row c e (.call nt args :: rest) (ws ++ w) (n :: ns)
  | skip (next : Row c e rest ws ns) : Row c e (.opt a :: rest) ws ns
  | take (next : Row c e (a :: rest) ws ns) : Row c e (.opt a :: rest) ws ns
  | unused (ignore : used a = false) : Row c e (a :: rest) ws ns

def forward : List Argument := [.pass .Yield,.pass .Await,.pass .Return]
def base (a : Bool) : List Argument := [.off .Yield,if a then .on .Await else .off .Await,.off .Return]

theorem pass (c : Config) (a : Bool) : bindArgs c (mode a) forward = mode a := by
  funext p; cases p <;> rfl

theorem initial (c : Config) (e : Env) (a : Bool) : bindArgs c e (base a) = mode a := by
  funext p; cases a <;> cases p <;> rfl

theorem inactive (c : Config) (e : Env) : bindArgs c e [] = mode false := by
  funext p;cases p <;> rfl

theorem active (a : Bool) : parameters (mode a) = params a := by cases a <;> rfl

theorem singleton_list (h : Term w n (fun x => item m a (x.render a))) :
    Series w (listNode m a [n]) m a := by
  obtain ⟨x,rfl,rfl⟩ := h
  refine ⟨x.add .nil,rfl,?_,?_⟩ <;> cases x <;> first | rfl | intro h;cases h

theorem longer_list (pre : Series w n m a) (h : Term v k (fun x => item m a (x.render a))) :
    Series (v ++ w) (listNode m a [n,k]) m a := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨p,rfl,_,prior⟩ := pre
  refine ⟨x.add p,(x.code).symm,?_,?_⟩
  · cases x <;> intro h <;> cases h
  · rw [Leaf.snoc,prior];rfl

theorem contents_eq (h : x ≠ Sequence.nil) :
    contents m a x = [.production (if m then .ModuleBody else .ScriptBody) [] (render m a x)] := by
  cases x <;> first | contradiction | rfl

end Ecma262.Runtime.SourceAgreement.Blocks
