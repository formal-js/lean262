module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteRanges

@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

theorem strings (tag : nt = .ClassString ∨ nt = .NonEmptyClassString)
    (mem : r ∈ productions {} nt) (cs : ClassRow r.rhs xs ys) :
    Same nt (.production nt ts ρ xs) (.production nt us ρ ys) := by
  have ps := cs.safe
  have may := cs.may
  rcases tag with rfl|rfl
  · change _ ∈ rulesClassString at mem
    rcases List.mem_cons.mp mem with rfl|last
    · cases cs;exact ⟨.node (by decide) ps rfl (by intros;rfl),rfl,rfl⟩
    cases List.mem_singleton.mp last
    cases cs with | call h tail =>
      cases tail
      refine ⟨.node (by decide) ps rfl (by intros;rfl),?_,h.obs⟩
      unfold mayContainStrings at may ⊢
      conv => lhs; rw [folded]
      conv => rhs; rw [folded]
      simp only [Node.children,may]
  change _ ∈ rulesNonEmptyClassString at mem
  cases List.mem_singleton.mp mem
  cases cs with
  | call h tail =>
    cases tail with
    | skip last =>
      cases last
      exact ⟨.node (by decide) ps rfl (by intros;rfl),rfl,h.obs.2⟩
    | take next =>
      cases next with
      | call i last =>
        cases last
        refine ⟨.node (by decide) ps rfl (by intros;rfl),rfl,?_⟩
        have a := h.obs.2
        have b := i.obs
        simp only [Observed] at b ⊢
        unfold compileClassSetString at a b ⊢
        conv => lhs;rw [folded]
        conv => rhs;rw [folded]
        simp only [Node.children,List.map_cons,List.map_nil,a,b]
        rfl

theorem bracket (mem : r ∈ productions {} .CharacterClass) (cs : ClassRow r.rhs xs ys) :
    Same .CharacterClass (.production .CharacterClass ts ρ xs)
      (.production .CharacterClass us ρ ys) := by
  have ps := cs.safe
  change _ ∈ rulesCharacterClass at mem
  simp only [rulesCharacterClass,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  all_goals cases cs <;> repeat' (rename_i tail; change ClassRow _ _ _ at tail; cases tail)
  all_goals
    rename_i opening s t e left right h closing
    have stable : Safe (.production .CharacterClass ts ρ [.terminal opening,
        .production .ClassContents s e left, .terminal closing])
        (.production .CharacterClass us ρ [.terminal opening, .production .ClassContents t e right,
        .terminal closing]) := by
      refine .node (by decide) ps rfl ?_
      intros;simp only [validPatternNode,h.may]
    refine ⟨stable,rfl,?_⟩
    intro a b env
    refine ⟨.node (by decide) (.cons stable .nil) rfl (by intros;rfl),?_⟩
    intros
    conv => lhs;rw [describe]
    conv => rhs;rw [describe]
    simp only [Option.map_some,h.shape rfl]

def structural : NT → Bool
  | .CharacterClass | .ClassContents | .NonemptyClassRanges | .NonemptyClassRangesNoDash
  | .ClassAtom | .ClassSetExpression | .ClassUnion | .ClassIntersection | .ClassSubtraction
  | .ClassSetRange | .ClassSetOperand | .NestedClass | .ClassStringDisjunction
  | .ClassStringDisjunctionContents | .ClassString | .NonEmptyClassString => true
  | _ => false

theorem observe (act : structural nt = true) (mem : r ∈ productions {} nt)
    (cs : ClassRow r.rhs xs ys) (source : xs.flatMap Node.span = ts)
    (out : ys.flatMap Node.span = us) :
    Same nt (.production nt ts ρ xs) (.production nt us ρ ys) := by
  unfold structural at act;split at act <;> try contradiction
  all_goals
    first | exact bracket mem cs | exact atom mem cs source out
          | exact interval mem cs | exact ranges (by decide) mem cs
          | exact sets (by decide) mem cs | exact strings (by decide) mem cs

end Ecma262.RegExp.Reader.ClassRewrite
