module

public import Ecma262.Grammar.Chart.Failure
public import Ecma262.Grammar.Chart.AllParses

@[expose] public section

namespace Ecma262.Grammar.Chart.Total
open ASI

/-- A witness or a proof excluding every witness, including ambiguous
parses which share the same start and end. -/
inductive Answer (P : α → Prop) where
  | yes (x : α) (ok : P x)
  | no (exclude : ∀ x, ¬ P x)

variable {α β : Type} {c : Config} {goal : NT} {args : List Argument} {src : Source}

def choose (P : β → Prop) (R : α → β → Prop)
    (read : ∀ a, Answer (R a)) (xs : List α) (keep : ∀ a ∈ xs, ∀ b, R a b → P b)
    (covers : ∀ b, P b → ∃ a ∈ xs, R a b) : Answer P :=
  match xs with
  | [] => .no (by simpa using covers)
  | a :: tail =>
    match read a with
    | .yes b ok => .yes b (keep a (.head _) b ok)
    | .no impossible => choose P R read tail (fun y m => keep y (.tail _ m)) (by
        intro b p
        obtain ⟨y,mem,r⟩ := covers b p
        rcases List.mem_cons.mp mem with rfl|m
        · exact False.elim (impossible b r)
        · exact ⟨_,m,r⟩)

/-- Each candidate is tested on its actual tree. This allows questions
about a particular static semantic property as well as pure recognition. -/
abbrev Refiner (c : Config) :=
  (raw : Node) → (test : Node → Bool) →
    Answer (fun tree => FullyRefines c raw tree ∧ test tree = true)

def fromList (all : (raw : Node) → {xs : List Node // ∀ t, t ∈ xs ↔ FullyRefines c raw t}) :
    Refiner c := fun raw test =>
  let items := all raw
  match found : items.val.find? test with
  | some t => .yes t ⟨(items.property t).mp (List.mem_of_find?_eq_some found),
      List.find?_some found⟩
  | none => .no (fun t ok => by
      have h := List.find?_eq_none.mp found t ((items.property t).mpr ok.1)
      simp [ok.2] at h)

def Matches (test : Node → Bool) (original : Stream) (mask : List Bool)
    (d : Parse c goal args tokens) (tree : Node) : Prop :=
  Steps c goal args [] original tokens mask (roles .other d) ∧
  FullyRefines c (root d) tree ∧ test (restoreSpans mask tree) = true

def one (tests : PrefixTests c goal args Empty) (refine : Refiner c)
    (test : Node → Bool) (original : Stream) (mask : List Bool)
    (d : Parse c goal args tokens) : Answer (Matches test original mask d) :=
  match unexceptional (insertions tests original mask d) with
  | .isFalse block => .no fun _ h => block h.1
  | .isTrue steps =>
    match refine (root d) (fun t => test (restoreSpans mask t)) with
    | .yes t ok => .yes t ⟨steps,ok⟩
    | .no reject => .no fun t h => reject t h.2

def Leaf (c : Config) (goal : NT) (args : List Argument)
    (test : Node → Bool) (original tokens : Stream) (mask : List Bool) (tree : Node) : Prop :=
  ∃ d : Parse c goal args tokens, Matches test original mask d tree

def leaf (tests : PrefixTests c goal args Empty) (refine : Refiner c) (test : Node → Bool)
    (fastFuel : Nat) (original tokens : Stream) (mask : List Bool) :
    Answer (Leaf c goal args test original tokens mask) :=
  let parses := totalParses c goal args tokens fastFuel
  choose _ (Matches test original mask) (one tests refine test original mask)
    parses.val (fun d _ _ ok => ⟨d,ok⟩)
    (fun _ ⟨d,ok⟩ => ⟨d,parses.property d,ok⟩)

def Wanted (c : Config) (goal : NT) (args : List Argument)
    (src : Source) (test : Node → Bool) (tree : Node) :=
  RefinedText c goal args src tree ∧ test tree = true

theorem Answer.iff_exists {P : α → Prop} (a : Answer P) :
    (match a with | .yes .. => True | .no .. => False) ↔ ∃ x, P x := by
  cases a with
  | yes x ok => exact ⟨fun _ => ⟨x,ok⟩,fun _ => trivial⟩
  | no exclude => exact ⟨False.elim,fun ⟨x,ok⟩ => exclude x ok⟩

end Ecma262.Grammar.Chart.Total
