module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteSets

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

private theorem ordinary {x y : Node} {s t : Grammar.Stream}
    (span : x.span = s) (dest : y.span = t)
    (vx : ∀ ts e, characterValue (.production .ClassAtom ts e [x]) = characterValue x)
    (vy : ∀ ts e, characterValue (.production .ClassAtom ts e [y]) = characterValue y)
    (p : Point x y) :
    Point (.production .ClassAtom s ρ [x]) (.production .ClassAtom t ρ [y]) := by
  have value := (vx s ρ).trans (p.value.trans (vy t ρ).symm)
  have left : isCharacterClass (.production .ClassAtom s ρ [x]) = isCharacterClass x := by
    unfold isCharacterClass Node.contains; rw [folded];simp [Node.children,Node.symbol]
  have right : isCharacterClass (.production .ClassAtom t ρ [y]) = isCharacterClass y := by
    unfold isCharacterClass Node.contains; rw [folded];simp [Node.children,Node.symbol]
  by_cases yes : isCharacterClass x = true
  · cases p.fixed yes
    cases span;cases dest
    exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  have no := Bool.eq_false_iff.mpr yes
  have no' := left.trans no
  have no'' := right.trans (p.cls.symm.trans no)
  refine ⟨?_,value,no'.trans no''.symm,fun bad => (yes (left.symm.trans bad)).elim⟩
  unfold ShapeEq
  conv => lhs; rw [describeSet]
  conv => rhs; rw [describeSet]
  simp only [no',no'',Bool.false_eq_true,dite_false,value]

theorem atom (mem : r ∈ productions {} .ClassAtom) (cs : ClassRow r.rhs xs ys)
    (source : xs.flatMap Node.span = ts) (out : ys.flatMap Node.span = us) :
    Same .ClassAtom (.production .ClassAtom ts ρ xs) (.production .ClassAtom us ρ ys) := by
  have ps := cs.safe
  change _ ∈ rulesClassAtom at mem
  rcases List.mem_cons.mp mem with rfl|last
  · cases cs;rename_i more;cases more
    cases source; cases out; exact .fixed _ (by decide) _
  cases List.mem_singleton.mp last
  cases cs with
  | call h more =>
    cases more
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at source out
    exact ⟨.node (by decide) ps rfl (by intros;rfl),rfl,
      ordinary source out (fun _ _ => rfl) (fun _ _ => rfl) h.obs⟩

theorem ranges (tag : nt = .NonemptyClassRanges ∨ nt = .NonemptyClassRangesNoDash)
    (mem : r ∈ productions {} nt) (cs : ClassRow r.rhs xs ys) :
    Same nt (.production nt ts ρ xs) (.production nt us ρ ys) := by
  have ps := cs.safe
  rcases tag with rfl|rfl
  all_goals
    first | change _ ∈ rulesNonemptyClassRanges at mem
          | change _ ∈ rulesNonemptyClassRangesNoDash at mem
    simp only [rulesNonemptyClassRanges,rulesNonemptyClassRangesNoDash,List.mem_cons,
      List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
  all_goals
    cases cs <;> repeat' (rename_i tail; change ClassRow _ _ _ at tail; cases tail)
  all_goals
    refine ⟨.node (by decide) ps rfl ?_,rfl,?_⟩
    · intros
      first | rfl | (rename_i a _ _ _ _ _ _ b _ _ _ _ _ _ _ _ _ _ _
                     have left := a.obs;have right := b.obs
                     simp only [Observed] at left right
                     simp only [validPatternNode,validClassRange,orderedEndpoints,left.cls,right.cls,left.value,right.value])
    simp only [Observed,ShapeEq]
    conv => lhs; rw [describeSet]
    conv => rhs; rw [describeSet]
    first
    | (rename_i a _ _ _ _ _ _ b _ _ _ _ _ tail
       have left := a.obs;have right := b.obs
       simp only [Observed] at left right
       simp only [left.cls,right.cls,left.value,right.value,left.shape.eq,right.shape.eq,tail.shape rfl])
    | (rename_i a _ _ _ _ _ tail; have left := a.obs; simp only [Observed] at left
       simp only [left.shape.eq,tail.shape rfl])
    | (rename_i a;exact a.obs.shape.eq)

theorem interval (mem : r ∈ productions {} .ClassSetRange) (cs : ClassRow r.rhs xs ys) :
    Same .ClassSetRange (.production .ClassSetRange ts ρ xs) (.production .ClassSetRange us ρ ys) := by
  have ps := cs.safe
  change _ ∈ rulesClassSetRange at mem
  cases List.mem_singleton.mp mem
  cases cs <;> repeat' (rename_i tail; change ClassRow _ _ _ at tail; cases tail)
  rename_i a _ _ _ _ _ _ b
  have left := a.obs.1;have right := b.obs.1
  refine ⟨.node (by decide) ps rfl ?_,rfl,?_⟩
  · intros; simp only [validPatternNode,orderedEndpoints,left.value,right.value]
  simp only [Observed,ShapeEq]
  conv => lhs; rw [describeSet]
  conv => rhs; rw [describeSet]
  simp only [left.cls,right.cls,left.value,right.value,left.shape.eq,right.shape.eq]

end Ecma262.RegExp.Reader.ClassRewrite
