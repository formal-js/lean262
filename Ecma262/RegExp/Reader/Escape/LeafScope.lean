module

public import Ecma262.RegExp.Reader.Escape.LeafReferences

@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The remaining separate character-set compilation obligations. Neither
a CharacterEscape nor a numeric or named backreference needs a premise
here. Basic class escapes are proved from their productions below. -/
def Required (annex : Bool) (m : Mode) : Node → Prop
  | n@(.production .CharacterClass ..) =>
      ∀ ic, (compileCharacterClass m ic n annex).isSome = true
  | n@(.production .CharacterClassEscape _ _ [_,_,_]) =>
      ∀ ic, (compileToCharSet m ic n annex).isSome = true
  | _ => True

def Available (annex : Bool) (m : Mode) (tree : Node) : Prop :=
  tree.fold fun n below => Required annex m n ∧ ∀ p ∈ below, p

def intrinsic (tree : Node) : Bool :=
  tree.fold fun n below => below.all id && match n with
    | .production .CharacterClass .. | .token .CharacterClass ..
    | .production .CharacterClassEscape _ _ [_,_,_] => false
    | _ => true

variable {node sub root : Node} {a : Bool} {m : Mode} {k : Context} {path : List Nat}

theorem available_iff : Available a m node ↔ Required a m node ∧
    ∀ x ∈ node.children, Available a m x := by
  unfold Available
  rw [folded]
  exact and_congr_right fun _ => ⟨fun q x hm => q _ (List.mem_map_of_mem hm),
    fun q _ hm => by obtain ⟨x,m,rfl⟩ := List.mem_map.mp hm;exact q x m⟩

theorem supply (h : intrinsic node = true) : Available a m node := by
  induction node using Supplemental.childrenInduction with
  | step n ih =>
    unfold intrinsic at h
    rw [folded,List.all_map] at h
    obtain ⟨below,localOk⟩ := Bool.and_eq_true_iff.mp h
    apply available_iff.mpr
    refine ⟨?_,fun x mem => ih x mem (List.all_eq_true.mp below x mem)⟩
    unfold Required; split <;> first | contradiction | trivial

/-- Retain the static checks of *this* occurrence with the original
enclosing pattern and capture count, even when modifiers change the
local record or a lookbehind reverses matching direction. -/
structure Site (k : Context) (m : Mode) (root node : Node) : Prop where
  unicode : hasEitherUnicodeFlag m = true
  valid : checks k root (countLeftCapturingParensWithin root) node
  sets : Available k.annex m node

theorem Site.valid_here (x : Site k m root node) :
    validPatternNode k.annex k.sets root (countLeftCapturingParensWithin root) node :=
  (checks_iff.mp x.valid).1

theorem Site.down (x : Site k m root node) {i : Nat} (e : node.children[i]? = some sub) :
    Site k m root sub :=
  ⟨x.unicode,(checks_iff.mp x.valid).2 sub (List.mem_of_getElem? e),
    (available_iff.mp x.sets).2 sub (List.mem_of_getElem? e)⟩

def Body (node : Node) : Prop :=
  ∀ (k : Context) {m : Mode} root path, Position root node path → Site k m root node →
    ∀ (r : Record m), r.capturingGroupsCount = countLeftCapturingParensWithin root →
      ∀ dir : Direction, (node.fold (Compilation.emit root k.annex) path r dir).isSome = true

theorem child {i : Nat} {r : Record m} {dir : Direction} (pos : Position root node path)
    (site : Site k m root node) (count : r.capturingGroupsCount = countLeftCapturingParensWithin root)
    (on : Body sub) (edge : node.children[i]? = some sub) :
    (sub.fold (Compilation.emit root k.annex) (path ++ [i]) r dir).isSome = true :=
  on _ _ _ (pos.child edge) (site.down edge) _ count _

theorem index (p : Position root node path) :
    (countLeftCapturingParensBefore root path).isSome = true := Ecma262.RegExp.Reader.NestedRewrite.Compiles.index p

theorem bind {α β : Type} {x : Option α} {f : α → Option β}
    (head : x.isSome = true) (next : ∀ a, (f a).isSome = true) : (x.bind f).isSome = true := Ecma262.RegExp.Reader.UnicodeRewrite.Domain.good_bind head next



theorem clean (h : intrinsic node = true) : EscapedRewrite.classesClean node = true := by
  induction node using Supplemental.childrenInduction with
  | step n ih =>
    unfold intrinsic at h
    rw [folded,List.all_map] at h
    obtain ⟨below,localOk⟩ := Bool.and_eq_true_iff.mp h
    apply (EscapedRewrite.clean_iff n).mpr
    refine ⟨?_,List.all_eq_true.mpr fun x mem => ih x mem (List.all_eq_true.mp below x mem)⟩
    intro eq
    cases n <;> simp [Node.symbol] at eq
    all_goals subst_vars; contradiction

end Ecma262.RegExp.Reader.Leaf
