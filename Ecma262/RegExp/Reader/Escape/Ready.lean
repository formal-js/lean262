module

public import Ecma262.RegExp.Reader.Escape.Select
public import Ecma262.RegExp.Reader.Escape.Runs

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell
open Grammar Forests

/-- These are necessary for *every* spelling satisfying EscapePattern.
They include the partial compiler and capture-name domain restrictions,
rather than assuming all syntax is compilable by the current runtime. -/
structure Ready (slots : Slots) : Prop where
  flags : validFlags slots.flags = true
  parsed : Escape.parses slots slots.source slots.pattern
  compiled : ∃ fn, compile slots.pattern slots.annexB slots.record = some fn
  named : ∃ names, captureNames slots.pattern = some names

variable {slots : Slots} {out : JSString}

theorem Ready.necessary (h : EscapePattern slots out) : Ready slots := by
  obtain ⟨flags,parsed,_,_,_,⟨fn,ok,_⟩,names,named,_⟩ := h
  exact ⟨flags,parsed,⟨fn,ok⟩,names,named⟩

def ready (slots : Slots) (fastFuel : Nat) : Decidable (Ready slots) := by
  letI := parsedOriginal slots fastFuel
  refine decidable_of_iff (validFlags slots.flags = true ∧
    Escape.parses slots slots.source slots.pattern ∧
    (Executable.compiled slots).isSome = true ∧
    (captureNames slots.pattern).isSome = true) ?_
  · have compiled : (Executable.compiled slots).isSome =
        (compile slots.pattern slots.annexB slots.record).isSome := by
      conv => rhs; rw [← Executable.compiled_eq,Option.isSome_map]
    rw [compiled,Option.isSome_iff_exists,Option.isSome_iff_exists]
    exact ⟨fun ⟨f,p,c,n⟩ => ⟨f,p,c,n⟩, fun h => ⟨h.flags,h.parsed,h.compiled,h.named⟩⟩

local instance : DecidableEq Node := sameNode

/-- A structural *sufficient* condition for the all-input, all-position
semantic obligation. No converse from matcher extensionality to shape
equality is assumed. The two special cases are identity, which works
even with no shape, and the empty source rewritten as (?:). -/
def shape (annex : Bool) (tree : Node) : Option Shape :=
  (describe tree annex tree []).map Subtype.val

def Aligned (slots : Slots) (tree : Node) : Prop :=
  slots.pattern = tree ∨
  (emptySyntax slots.pattern = true ∧ emptySyntax tree = true) ∨
  (countLeftCapturingParensWithin slots.pattern = countLeftCapturingParensWithin tree ∧
    captureNames slots.pattern = captureNames tree ∧
    Runs.Compatible (slots.source.val.headD 0) slots.source.val.length
      (shape slots.annexB slots.pattern) (shape slots.annexB tree))

instance (slots : Slots) (tree : Node) : Decidable (Aligned slots tree) := by
  unfold Aligned
  infer_instance

theorem Aligned.sound (ok : Ready slots) {tree : Node} (h : Aligned slots tree) :
    Escape.equivalent slots tree := by
  rcases h with rfl | ⟨a,b⟩ | ⟨count,names,same⟩
  · obtain ⟨fn,compiled⟩ := ok.compiled
    obtain ⟨ns,named⟩ := ok.named
    exact ⟨⟨fn,compiled,compiled⟩,ns,named,named⟩
  · exact empty_equivalent slots tree a b
  · obtain ⟨fn,compiled⟩ := ok.compiled
    obtain ⟨ns,named⟩ := ok.named
    refine ⟨⟨fn,compiled,?_⟩,ns,named,names.symm.trans named⟩
    rw [← sameRecord slots tree count,← Runs.agree same]
    exact compiled

def CanDisplay (slots : Slots) (out : JSString) : Prop :=
  Escape.literal out slots.flags ∧ ∃ tree, Escape.parses slots out tree ∧ Aligned slots tree

theorem CanDisplay.sound (ok : Ready slots) (h : CanDisplay slots out) :
    EscapePattern slots out := by
  obtain ⟨lexical,tree,parsed,aligned⟩ := h
  exact ⟨ok.flags,ok.parsed,lexical,tree,parsed,aligned.sound ok⟩

theorem CanDisplay.identity (ok : Ready slots) (h : Escape.literal slots.source slots.flags) :
    CanDisplay slots slots.source :=
  ⟨h,slots.pattern,ok.parsed,.inl rfl⟩

def canDisplay (slots : Slots) (source : JSString) (fastFuel : Nat) (ok : Ready slots) :
    Decidable (CanDisplay slots source) :=
  match literal source slots.flags fastFuel with
  | .isFalse no => .isFalse (fun h => no h.1)
  | .isTrue lexical =>
    if same : source = slots.source then
      .isTrue (by subst source; exact CanDisplay.identity ok lexical)
    else
      match matching slots source (fun t => decide (Aligned slots t)) fastFuel with
      | .found tree h => .isTrue ⟨lexical,tree,h.1,of_decide_eq_true h.2⟩
      | .absent no => .isFalse (fun ⟨_,tree,parsed,h⟩ => no ⟨tree,parsed,decide_eq_true h⟩)

/-- No extra search condition on the source itself. Lexical
admissibility and the existence of *any* compliant spelling suffice. -/
theorem input_iff (slots : Slots) :
    EscapePattern slots slots.source ↔ Ready slots ∧ Escape.literal slots.source slots.flags :=
  ⟨fun h => ⟨Ready.necessary h,h.2.2.1⟩,
    fun ⟨ok,literal⟩ => (CanDisplay.identity ok literal).sound ok⟩

end Ecma262.RegExp.Reader.Respell
