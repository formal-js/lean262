module

public import Ecma262.RegExp.Reader.Escape.LeadingTerms
public import Ecma262.RegExp.Reader.Escape.LeadingLiteral

@[expose] public section

namespace Ecma262.RegExp.Reader.Leading
open Grammar PatternGrammar Respell
open Respell.AnnexMixed Respell.AnnexMixed.Compact

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {tail : Grammar.Stream} {xs ys : Source} {s t : Shape} {node : Node}

theorem Compiles.seq (l : Compiles s) (r : Compiles t) : Compiles (.sequence s t) := by
  intro record
  obtain ⟨_,le⟩ := l record
  obtain ⟨_,re⟩ := r record
  rw [Shape.denote,le,re]
  exact ⟨_,rfl⟩

theorem emptyAlternative : Reads .Alternative tail [] := by
  have start : Read tail .Alternative pass [] [] := by
    apply unranked [] (.head _) rfl rfl
    intro _ _ d o;exact ⟨d,o,rfl⟩
  exact ⟨_,.empty,start,⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨_,rfl⟩⟩

theorem appendTerm (left : Reads .Alternative (input ys ++ tail) xs) (right : Reads .Term tail ys) :
    Reads .Alternative tail (xs ++ ys) := by
  obtain ⟨node,s,a,ra,ca⟩ := left
  obtain ⟨term,t,b,rb,cb⟩ := right
  refine ⟨_,_,?_,ra.next rb env (input (xs ++ ys)),ca.seq cb⟩
  exact unranked [.call .Alternative pass,.call .Term pass] (.tail _ (.head _)) rfl rfl
    (plus a b)

/-- A lone c is the lookahead on the first term, and is then consumed
as an ordinary ExtendedPatternCharacter in the second term. -/
theorem backslashCTerms : Reads .Term (input [99]) [92] ∧ Reads .Term [] [99] := by
  have a : Read (input [99]) .ExtendedAtom named [92] [.terminal (input [92])] := by
    refine build rulesExtendedAtom[2] (List.getElem_mem ..) rfl noConditions rfl ?_ ?_
    · intro _
      refine ⟨rulesExtendedAtom.take 2,rulesExtendedAtom.drop 3,rfl,?_⟩
      intro rule mem
      change rule ∈ [rulesExtendedAtom[0],rulesExtendedAtom[1]] at mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact Bound.exclude (ps := [92]) (tail := input [99]) rfl
      · cases List.mem_singleton.mp h
        rintro ⟨_,_,_,_,_,pair⟩
        change Derives grammar env [.chars [92],.call .AtomEscape atomArgs] _ _ at pair
        obtain ⟨_,slash,atom⟩ := (Chart.Body.cons_iff _).mp pair
        cases Bound.one 92 (ts := input [99]) slash
        exact noC atom
    · intro body finish d good
      exact ⟨.chars (ps := [92]) (ts := input [99]) rfl (.look rfl d),good,rfl⟩
  have left : Reads .Term (input [99]) [92] := by
    refine ⟨_,.token [92],build rulesTerm_B[6] (List.getElem_mem ..) rfl off rfl
      (termPriority (p := 99) (by decide)) a,?_,?_⟩
    · exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩
    · exact fun _ => ⟨_,rfl⟩
  obtain ⟨_,read,rep⟩ := plain_letter 99 (by decide)
  have right : Reads .Term [] [99] := by
    refine ⟨_,_,?_,rep,fun _ => ⟨_,rfl⟩⟩
    intro body finish d ok
    exact read d ok (by change ∀ n ∈ [99], n ∉ [42,43,63,123]; simp)
  exact ⟨left,right⟩

theorem backslashC : Reads .Alternative [] [92,99] :=
  appendTerm (appendTerm emptyAlternative backslashCTerms.1) backslashCTerms.2

theorem alternative (p : CodePoint) (small : p.val < 65536) : Reads .Alternative [] [92,p] := by
  by_cases c : p.val = 99
  · cases show p = 99 from Fin.ext c;exact backslashC
  · exact appendTerm emptyAlternative (completeTerm small c)

theorem pattern (h : Reads .Alternative [] xs) :
    ∃ node s, success true xs false false node ∧ Represents node s ∧ Compiles s := by
  obtain ⟨node,shape,read,rep,good⟩ := h
  let disj := prod .Disjunction xs [node]
  have disjunction : Read [] .Disjunction pass xs [node] :=
    unranked [.call .Alternative pass] (.head _) rfl rfl read
  have result : Read [] .Pattern goal xs [disj] :=
    unranked [.call .Disjunction pass] (.head _) rfl rfl disjunction
  obtain ⟨d,ok,tree⟩ := result (Derivation.done (ts := [])) True.intro
  have head {ys} (r : Parse grammar .Pattern goal ys) : r.forest = [root r] := by
    cases r with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  have meaning : Represents (root d) shape := by
    rw [List.singleton_inj.mp ((head d).symm.trans tree)]
    exact (rep.single .Disjunction _ _ (.inr rfl)).single .Pattern _ _ (.inl rfl)
  have derivation : ∃ d : Parse grammar .Pattern goal (input xs), ordered d ∧ Represents (root d) shape :=
    by rw [← List.append_nil (input xs)]; exact ⟨d,ok,meaning⟩
  obtain ⟨d,o,m⟩ := derivation
  have pass : accepted true false false false xs (root d) :=
    ⟨0,d,ordered_recursively _ o,rfl,m.counted.symm,valid d m⟩
  refine ⟨root d,shape,⟨root d,pass,?_⟩,m,good⟩
  rw [m.unnamed];simp

theorem Compiles.pattern (meaning : Represents node s) (good : Compiles s)
    (record : Record .bmp) : ∃ f, compile node true record = some f := by
  obtain ⟨fn,pass⟩ := good record
  obtain ⟨entry,_,eq⟩ := Option.map_eq_some_iff.mp meaning.shape_eq
  refine ⟨compilePattern record fn,?_⟩
  rw [compile,compileSubpattern,entry.property,eq,pass];rfl

variable {flags : JSString}

/-- This covers all BMP *patterns*, including the four line terminators.
Literal spelling is a separate grammatical condition. -/
theorem initialized (u : Unit16) (h : Flags flags) :
    ∃ tree, Ready (bmp (Leading.source u) flags tree) := by
  obtain ⟨tree,s,pass,rep,good⟩ := pattern (alternative (UTF16.single u) u.isLt)
  refine ⟨tree,h.valid,?_,?_,[],rep.names⟩
  · change success true (text (Leading.source u) (hasEitherUnicodeFlag (modeOf flags)))
      (flags.val.contains 117) (flags.val.contains 118) tree
    rw [h.mode,h.noU,h.noV];exact pass
  · let slots := bmp (Leading.source u) flags tree
    change ∃ fn, compile tree true slots.record = some fn
    have mode : modeOf slots.flags = .bmp := h.mode
    generalize slots.record = recd
    generalize modeOf slots.flags = m at mode recd
    subst m
    exact good.pattern rep recd

end Ecma262.RegExp.Reader.Leading
