module

public import Ecma262.RegExp.Reader.Escape.Bounds

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell
open Grammar PatternGrammar GroupBounds

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

private abbrev params := [Argument.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]

private theorem null_call {env args nt ts} (d : Chart.D c env [.call nt args] ts [])
    (nil : ts = []) :
    ∃ r ∈ productions c nt, ∃ sub : Chart.D c (bindArgs c env args) r.rhs [] [],
      d.forest = [.production nt [] (bindArgs c env args) sub.forest] := by
  cases d with
  | @call _ r _ _ part tail _ _ mem _ inner _ next =>
    cases next
    simp at nil
    subst part
    exact ⟨_,mem,inner,rfl⟩

private theorem unfilled (d : Parse c .Pattern args []) : emptySyntax (root d) = true := by
  have single {ts} (d : Parse c .Pattern args ts) : d.forest = [root d] := by
    cases d with
    | call _ _ _ _ next => cases next; simp [root,Derivation.forest]
  have one := single d
  obtain ⟨r,mem,sub,top⟩ := null_call d rfl
  change r ∈ rulesPattern at mem
  simp only [rulesPattern,List.mem_singleton] at mem
  subst r
  obtain ⟨r,mem,inner,disj⟩ := null_call sub rfl
  change r ∈ rulesDisjunction at mem
  simp only [rulesDisjunction,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  case inr =>
    have no := Chart.LexicalTotal.Rank.zero (lex := false) inner rfl rfl
    contradiction
  obtain ⟨r,mem,leaf,alt⟩ := null_call inner rfl
  change r ∈ rulesAlternative at mem
  simp only [rulesAlternative,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  case inr =>
    have no := Chart.LexicalTotal.Rank.zero (lex := false) leaf rfl rfl
    contradiction
  cases leaf
  rw [top,disj,alt] at one
  rw [← (List.singleton_inj.mp one)]
  rfl

private theorem empty_pass (ok : accepted annex u v named [] tree) : emptySyntax tree = true := by
  obtain ⟨_,d,_,rfl,_⟩ := ok
  exact unfilled d

theorem original_empty {slots : Slots} (ok : Ready slots) (source : slots.source = JSString.empty) :
    emptySyntax slots.pattern = true := by
  have h := ok.parsed
  have nil : text slots.source (hasEitherUnicodeFlag (modeOf slots.flags)) = [] := by
    rw [source,text]; split <;> rfl
  rw [Escape.parses,nil,ParsePattern,success] at h
  split at h
  · contradiction
  split at h
  · obtain ⟨first,p,q⟩ := h
    split at q
    · exact empty_pass q
    · rw [q]; exact empty_pass p
  · exact empty_pass h

local macro "patternHead" : tactic =>
  `(tactic| (
    iterate 2 refine Derivation.call (part := input src) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := input src) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine Derivation.call (part := []) (ts := input src) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl ?_))

local macro "patternTail" : tactic =>
  `(tactic| (
    refine .chars (ps := [40,63]) (ts := input [58,41]) rfl ?_
    refine Derivation.call (part := []) (ts := input [58,41]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl ?_
    refine .chars (ps := [58]) (ts := input [41]) rfl ?_
    refine Derivation.call (part := []) (ts := input [41]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.chars (ps := [41]) (ts := []) rfl .done)
    exact Derivation.call (part := []) (ts := input [41]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done))

private def normal (annex u v : Bool) (main : (annex && !u) = false) :
    Parse (config annex u true 0) .Pattern (arguments u v true) (input src) := by
  patternHead
  refine Derivation.call (part := input src) (ts := []) (r := rulesTerm[1]) ?_ (by simp [rulesTerm])
    ?_ rfl .done
  · change _ ∈ (if annex && !u then rulesTerm_B else rulesTerm)
    rw [main]
    exact List.getElem_mem ..
  refine Derivation.call (part := input src) (ts := []) (r := rulesAtom[5])
    (by exact List.getElem_mem ..) (by simp [rulesAtom]) ?_ rfl .done
  patternTail

private def legacy : Parse web .Pattern (arguments false false false) (input src) := by
  patternHead
  refine Derivation.call (part := input src) (ts := []) (r := rulesTerm_B[6])
    (by exact List.getElem_mem ..) ?_ ?_ rfl .done
  · simp only [rulesTerm_B,List.getElem_cons_succ,List.getElem_cons_zero,List.mem_singleton]
    rintro _ _ ⟨⟩
    rfl
  refine Derivation.call (part := input src) (ts := []) (r := rulesExtendedAtom[5])
    (by exact List.getElem_mem ..) (by simp [rulesExtendedAtom]) ?_ rfl .done
  patternTail

private theorem normal_order (main : (annex && !u) = false) :
    ordered (normal annex u v main) := by
  simp [normal,ordered,firstMatch,orderedChoice,config,main]

private theorem web_order : ordered legacy := by
  simp only [legacy,ordered,true_and,and_true]
  repeat' first | apply And.intro | exact GroupBounds.term rfl | exact GroupBounds.extended _ |
    exact fun impossible => by contradiction

private theorem normal_ok (annex u v : Bool) (main : (annex && !u) = false) :
    accepted annex u v true src (root (normal annex u v main)) := by
  refine ⟨0,_,ordered_recursively _ (normal_order main),rfl,rfl,?_⟩
  cases annex <;> cases u <;> cases v <;> first | contradiction | rfl

private theorem legacy_ok :
    accepted true false false false src (root legacy) :=
  ⟨0,_,ordered_recursively _ web_order,rfl,rfl,rfl⟩

private theorem group_ok (annex u v : Bool) (distinct : ¬(u && v) = true) :
    ∃ tree, success annex src u v tree ∧ emptySyntax tree = true := by
  unfold success
  simp only [ite_eq_right distinct]
  by_cases bmp : (annex && !(u || v)) = true
  · simp only [ite_eq_left bmp]
    exact ⟨root legacy,⟨root legacy,legacy_ok,rfl⟩,rfl⟩
  · simp only [ite_eq_right bmp]
    have main : (annex && !(u || v)) = false := Bool.eq_false_iff.mpr bmp
    exact ⟨_,normal_ok annex (u || v) v main,rfl⟩

/-- All flags, including both variants of the Annex B host. The empty
source cannot contain a term. The separate nonempty lexical witness
uses an unmodified, noncapturing group whose body has no terms. -/
theorem canDisplay_empty {slots : Slots} (ok : Ready slots) (source : slots.source = JSString.empty) :
    CanDisplay slots emptyGroup := by
  have distinct : ¬(slots.flags.val.contains 117 && slots.flags.val.contains 118) = true := by
    intro both
    have parse := ok.parsed
    rw [Escape.parses,ParsePattern,success,ite_eq_left both] at parse
    contradiction
  obtain ⟨tree,good,empty⟩ := group_ok slots.annexB _ _ distinct
  refine ⟨Printable.lexical Printable.empty_group ok.flags,tree,?_,
    .inr (.inl ⟨original_empty ok source,empty⟩)⟩
  have e : text emptyGroup (hasEitherUnicodeFlag (modeOf slots.flags)) = src := by
    rw [text]; split <;> rfl
  rw [Escape.parses,e]
  exact good

end Ecma262.RegExp.Reader.Respell
