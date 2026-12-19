import Ecma262.Grammar.PatternParameters
import Ecma262.Grammar.ParseFailure.First

namespace Checks.PatternParameters
open Ecma262 Ecma262.Grammar Ecma262.Grammar.ParseFailure
open Ecma262.RegExp Ecma262.RegExp.PatternGrammar
open Ecma262.Grammar.PatternParameters

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def web (active : Bool) := config true false active 1
def slashK := input [92,107]
def charK := input [107]

def excluded : List NT := [
  .CharacterClassEscape,.ControlEscape,.HexEscapeSequence,.RegExpUnicodeEscapeSequence,
  .LegacyOctalEscapeSequence,.NonZeroOctalDigit,.OctalDigit,.ZeroToThree,.FourToSeven,
  .SyntaxCharacter]

theorem excludesK (active : Bool) : Closed (web active) excluded 107 := by cases active <;> decide +kernel

private theorem ruleUsed (matchRule : Derives c env [.call nt args] ts rest) :
    ∃ r ∈ productions c nt,
      (∀ p b, (p,b) ∈ r.conditions → bindArgs c env args p = b) ∧
      (∃ part, ts = part ++ rest ∧ r.check.holds c (spelling part) = true) ∧
      Derives c (bindArgs c env args) r.rhs ts rest := by
  obtain ⟨d⟩ := matchRule
  cases d with
  | call mem on sub check done =>
    cases done
    exact ⟨_,mem,on,⟨_,rfl,check⟩,⟨sub⟩⟩

private theorem sourceConsumesOne (p : CodePoint) (tail : Grammar.Stream)
    (h : Derives c env [.call .SourceCharacter []] (input [p] ++ tail) rest) :
    rest = tail := by
  obtain ⟨r,mem,_,_,⟨sub⟩⟩ := ruleUsed h
  change r ∈ rulesSourceCharacter at mem
  simp only [rulesSourceCharacter,List.mem_singleton] at mem
  subst r
  cases sub with
  | char _ done => cases done; rfl

private theorem noKAt (ok : excludesFirst excluded 107 body = true)
    (d : Derives (web active) env body (charK ++ tail) rest) : False := by
  obtain ⟨d⟩ := d
  exact Closed.noStart (excludesK active) d ok (t := ⟨[107],false,[]⟩)
    (tail := tail) (suffix := []) rfl rfl

theorem sourceK (on : bindArgs (web active) env args .NamedCaptureGroups = true) :
    ¬Derives (web active) env [.call .SourceCharacterIdentityEscape args] (charK ++ tail) rest := by
  intro d
  obtain ⟨r,mem,enabled,⟨part,span,check⟩,sub⟩ := ruleUsed d
  change r ∈ rulesSourceCharacterIdentityEscape at mem
  simp only [rulesSourceCharacterIdentityEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Bool.noConfusion (on.symm.trans (enabled _ _ (.head _)))
  · have h := sourceConsumesOne 107 tail sub
    subst rest
    have eq := List.append_cancel_right span
    subst part
    contradiction

theorem identityK (on : bindArgs (web active) env args .NamedCaptureGroups = true) :
    ¬Derives (web active) env [.call .IdentityEscape args] (charK ++ tail) rest := by
  intro d
  obtain ⟨r,mem,_,_,sub⟩ := ruleUsed d
  change r ∈ rulesIdentityEscape_B at mem
  simp only [rulesIdentityEscape_B,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  all_goals try exact noKAt (by decide +kernel) sub
  exact sourceK (by exact on) sub

theorem characterK (on : bindArgs (web active) env args .NamedCaptureGroups = true) :
    ¬Derives (web active) env [.call .CharacterEscape args] (charK ++ tail) rest := by
  intro d
  obtain ⟨r,mem,_,_,sub⟩ := ruleUsed d
  change r ∈ rulesCharacterEscape_B at mem
  simp only [rulesCharacterEscape_B,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact noKAt (by decide +kernel) sub
  exact identityK (by exact on) sub

theorem classK (on : bindArgs (web active) env args .NamedCaptureGroups = true) :
    ¬Derives (web active) env [.call .ClassEscape args] (charK ++ tail) rest := by
  intro d
  obtain ⟨r,mem,_,_,sub⟩ := ruleUsed d
  change r ∈ rulesClassEscape_B at mem
  simp only [rulesClassEscape_B,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  all_goals try exact noKAt (by decide +kernel) sub
  exact characterK (by exact on) sub

private theorem consumeSlash (d : Derives (web active) env (.chars [92] :: body)
    (slashK ++ tail) rest) : Derives (web active) env body (charK ++ tail) rest := by
  obtain ⟨d⟩ := d
  generalize eq : slashK ++ tail = ts at d
  cases d with
  | @chars _ _ _ ts _ ps h next =>
    rcases ps with _|⟨p,_|⟨q,qs⟩⟩ <;> simp at h
    have taken : ts = charK ++ tail := (List.cons.inj eq).2.symm
    subst ts
    exact ⟨next⟩

theorem classAtomK (on : bindArgs (web active) env args .NamedCaptureGroups = true) :
    ¬Derives (web active) env [.call .ClassAtomNoDash args] (slashK ++ tail) rest := by
  intro d
  obtain ⟨r,mem,_,⟨part,span,check⟩,sub⟩ := ruleUsed d
  change r ∈ rulesClassAtomNoDash_B at mem
  simp only [rulesClassAtomNoDash_B,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · have h := sourceConsumesOne 92 (charK ++ tail) sub
    subst rest
    have eq : input [92] = part := List.append_cancel_right span
    subst part
    contradiction
  · exact classK (by exact on) (consumeSlash sub)
  · obtain ⟨look⟩ := consumeSlash sub
    cases look with
    | look test _ => contradiction

def classAtomOff (env : Env) (args : List Argument)
    (absent : bindArgs (web active) env args .NamedCaptureGroups = false)
    (bmp : bindArgs (web active) env args .UnicodeMode = false) (tail : Grammar.Stream) :
    Derivation (web active) (productions (web active)) env [.call .ClassAtomNoDash args] (slashK ++ tail) tail := by
  refine Derivation.call (part := slashK) (ts := tail) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := [92]) (ts := charK ++ tail) rfl ?_) rfl .done
  refine Derivation.call (part := charK) (ts := tail) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  refine Derivation.call (part := charK) (ts := tail)
    (r := ⟨[],[.call .IdentityEscape [.pass .UnicodeMode,.pass .NamedCaptureGroups]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := charK) (ts := tail) (r := ⟨[(.UnicodeMode,false)],_,.always⟩)
    (.tail _ (.tail _ (.head _))) ?_ ?_ rfl .done
  · intro p v h
    have eq : (p,v) = (Param.UnicodeMode,false) := List.mem_singleton.mp h
    cases eq
    exact bmp
  refine Derivation.call (part := charK) (ts := tail)
    (r := ⟨[(.NamedCaptureGroups,false)],_,.exclude [[99]]⟩) (.head _) ?_ ?_ rfl .done
  · intro p v h
    have eq : (p,v) = (Param.NamedCaptureGroups,false) := List.mem_singleton.mp h
    cases eq
    exact absent
  exact Derivation.call (part := charK) (ts := tail) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char rfl .done) rfl .done

private theorem earlierK (before : List Rule) (ok : before.all (fun r => excludesFirst excluded 107 r.rhs))
    (env : Env) (tail : Grammar.Stream) :
    ∀ prior ∈ before, ¬matchesRule (web active) (productions (web active)) env (charK ++ tail) prior := by
  rintro r mem ⟨_,_,_,_,_,sub⟩
  exact noKAt (List.all_eq_true.mp ok r mem) sub

private theorem slashExcluded (env : Env) (tail : Grammar.Stream) :
    ¬matchesRule (web active) (productions (web active)) env (slashK ++ tail)
      ⟨[],[.call .SourceCharacter []],.exclude [[92],[93],[45]]⟩ := by
  rintro ⟨_,part,rest,eq,check,sub⟩
  have h := sourceConsumesOne 92 (charK ++ tail) sub
  subst rest
  have eq : input [92] = part := List.append_cancel_right eq
  subst part
  contradiction

local macro "classPriorities" : tactic =>
  `(tactic| (
    · intro _
      refine ⟨rulesClassAtomNoDash_B.take 1,rulesClassAtomNoDash_B.drop 2,rfl,?_⟩
      intro prior h
      have eq : prior = ⟨[],[.call .SourceCharacter []],.exclude [[92],[93],[45]]⟩ :=
        List.mem_singleton.mp h
      subst prior
      exact slashExcluded _ _
    · intro _
      exact ⟨rulesClassEscape_B.take 4,[],rfl,earlierK _ rfl _ _⟩
    · intro _
      exact ⟨rulesCharacterEscape_B.take 6,[],rfl,earlierK _ rfl _ _⟩
    · intro _
      exact ⟨rulesIdentityEscape_B.take 2,[],rfl,earlierK _ rfl _ _⟩
    · intro _
      exact ⟨[],rulesSourceCharacterIdentityEscape.drop 1,rfl,by simp⟩
  ))

theorem classAtomOrdered (env : Env) (args : List Argument)
    (absent : bindArgs (web active) env args .NamedCaptureGroups = false)
    (bmp : bindArgs (web active) env args .UnicodeMode = false) (tail : Grammar.Stream) :
    ordered (classAtomOff env args absent bmp tail) := by
  simp only [classAtomOff,ordered,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try exact fun h => Bool.noConfusion h
  classPriorities

/-- For any suffix, the exact boundary at which the Annex B grammar
rejects a class escape when the named capture parameter is enabled.
This fails even without imposing ordered choice or early errors. -/
theorem class_atom_iff (env : Env) (args : List Argument)
    (bmp : bindArgs (web active) env args .UnicodeMode = false) (tail : Grammar.Stream) :
    (∃ d : Derivation (web active) (productions (web active)) env [.call .ClassAtomNoDash args]
      (slashK ++ tail) tail, ordered d) ↔
        bindArgs (web active) env args .NamedCaptureGroups = false := by
  constructor
  · rintro ⟨d,_⟩
    exact Bool.eq_false_iff.mpr fun on => classAtomK on ⟨d⟩
  · intro absent
    exact ⟨_,classAtomOrdered env args absent bmp tail⟩

/-- Prove that the earlier assertion and extended-atom alternatives
cannot match any prefix of the actual specimen. -/
def precludes (word : List Nat) (bad : List NT) : List Atom → Bool
  | .chars literal :: _ => !literal.isPrefixOf word
  | .call nt _ :: _ => bad.contains nt
  | _ => false

def noPrefix (active : Bool) (word : List Nat) (bad : List NT) : Bool :=
  bad.all fun nt => (productions (web active) nt).all fun r => precludes word bad r.rhs

theorem impossible (closed : noPrefix active word bad)
    (d : Derivation (web active) (productions (web active)) env rhs ts rest)
    (starts : spelling ts = word) (reject : precludes word bad rhs) : False := by
  induction d with
  | @chars lit _ _ ts _ ps eq _ _ =>
    have h : spelling (input ps ++ ts) = ps.map Fin.val ++ spelling ts := by
      change List.flatMap _ (input ps ++ ts) = _
      rw [List.flatMap_append]
      exact congrArg (· ++ spelling ts) (Ecma262.Grammar.spelling_of_input ps)
    rw [h,eq] at starts
    subst word
    have yes : lit.isPrefixOf (lit ++ spelling ts) := List.isPrefixOf_iff_prefix.mpr (List.prefix_append ..)
    simp [precludes,yes] at reject
  | call mem _ _ _ _ ih _ =>
    have all := List.all_eq_true.mp closed _ (List.contains_iff_mem.mp reject)
    exact ih starts (List.all_eq_true.mp all _ mem)
  | _ => contradiction

def blocked (word : List Nat) (bad : List NT) (r : Rule) : Bool :=
  r.conditions.contains (.UnicodeMode,true) || precludes word bad r.rhs

theorem earlier {before : List Rule} {env : Env} (bmp : env .UnicodeMode = false) (closed : noPrefix active (spelling ts) bad)
    (certificate : before.all (blocked (spelling ts) bad)) :
    ∀ prior ∈ before, ¬matchesRule (web active) (productions (web active)) env ts prior := by
  rintro r mem ⟨enabled,_,_,_,_,⟨d⟩⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp certificate r mem) with flag|fail
  · exact Bool.noConfusion (bmp.symm.trans (enabled _ _ (List.contains_iff_mem.mp flag)))
  · exact impossible closed d rfl fail

def classInput := input [91,92,107,93]
def groupInput := input [40,63,60,120,62,41]
def plus := input [43]
def afterGroup := classInput ++ plus
def sample := groupInput ++ (plus ++ afterGroup)
def source : Source := [40,63,60,120,62,41,43,91,92,107,93,43]

private theorem groupTerm (env : Env) (off : env .UnicodeMode = false) :
    firstMatch (web active) (productions (web active)) env .Term sample rulesTerm_B[5] := by
  intro _
  refine ⟨rulesTerm_B.take 5,rulesTerm_B.drop 6,rfl,?_⟩
  exact earlier (bad := [.QuantifiableAssertion,.Assertion]) off rfl rfl

private theorem classTerm (env : Env) (off : env .UnicodeMode = false) :
    firstMatch (web active) (productions (web active)) env .Term afterGroup rulesTerm_B[5] := by
  intro _
  refine ⟨rulesTerm_B.take 5,rulesTerm_B.drop 6,rfl,?_⟩
  exact earlier (bad := [.QuantifiableAssertion,.Assertion]) off rfl rfl

private theorem groupAtom (env : Env) (off : env .UnicodeMode = false) :
    firstMatch (web active) (productions (web active)) env .ExtendedAtom sample rulesExtendedAtom[4] := by
  intro _
  refine ⟨rulesExtendedAtom.take 4,rulesExtendedAtom.drop 5,rfl,?_⟩
  exact earlier (bad := [.CharacterClass]) off rfl rfl

private theorem classAtom (env : Env) (off : env .UnicodeMode = false) :
    firstMatch (web active) (productions (web active)) env .ExtendedAtom afterGroup rulesExtendedAtom[3] := by
  intro _
  refine ⟨rulesExtendedAtom.take 3,rulesExtendedAtom.drop 4,rfl,?_⟩
  exact earlier (bad := []) off rfl rfl

def params : List Argument := [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]

def repeatPlus (env : Env) (rest : Grammar.Stream) :
    Derivation (web active) (productions (web active)) env [.call .Quantifier []] (plus ++ rest) rest := by
  refine Derivation.call (part := plus) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := plus) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := [43]) (ts := rest) rfl .done) rfl .done

def termClass (env : Env) (bmp : env .UnicodeMode = false) :
    Derivation (web active) (productions (web active)) env [.call .Term params] afterGroup [] := by
  refine Derivation.call (part := afterGroup) (ts := []) (r := rulesTerm_B[5])
    (by exact List.getElem_mem ..) ?_ ?_ rfl .done
  · intro p b h
    have eq : (p,b) = (Param.UnicodeMode,false) := List.mem_singleton.mp h
    cases eq; exact bmp
  refine Derivation.call (part := classInput) (ts := plus) (r := rulesExtendedAtom[3])
    (by exact List.getElem_mem ..) (by simp [rulesExtendedAtom]) ?_ rfl (repeatPlus _ [])
  refine Derivation.call (part := classInput) (ts := plus) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [91]) (ts := input [92,107,93,43]) rfl (.look rfl ?_)) rfl .done
  refine Derivation.call (part := slashK) (ts := input [93,43])
    (r := ⟨[(.UnicodeSetsMode,false)],_,.always⟩)
    (.tail _ (.head _)) ?_ ?_ rfl (.chars (ps := [93]) (ts := plus) rfl .done)
  · intro p b h
    have eq : (p,b) = (Param.UnicodeSetsMode,false) := List.mem_singleton.mp h
    cases eq; rfl
  refine Derivation.call (part := slashK) (ts := input [93,43]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := slashK) (ts := input [93,43]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact classAtomOff _ [.pass .UnicodeMode] rfl rfl _

def termGroup (env : Env) (bmp : env .UnicodeMode = false) :
    Derivation (web active) (productions (web active)) env [.call .Term params] sample afterGroup := by
  refine Derivation.call (part := groupInput ++ plus) (ts := afterGroup) (r := rulesTerm_B[5])
    (by exact List.getElem_mem ..) ?_ ?_ rfl .done
  · intro p b h
    have eq : (p,b) = (Param.UnicodeMode,false) := List.mem_singleton.mp h
    cases eq; exact bmp
  refine Derivation.call (part := groupInput) (ts := plus ++ afterGroup) (r := rulesExtendedAtom[4])
    (by exact List.getElem_mem ..) (by simp [rulesExtendedAtom]) ?_ rfl (repeatPlus _ _)
  let fin := input [41,43,91,92,107,93,43]
  refine .chars (ps := [40]) (ts := input [63,60,120,62] ++ fin) rfl (.take ?_)
  refine Derivation.call (part := input [63,60,120,62]) (ts := fin)
    (r := ⟨[],_,.always⟩) (.head _) (by simp)
    (.chars (ps := [63]) (ts := input [60,120,62] ++ fin) rfl ?_) rfl ?_
  · refine Derivation.call (part := input [60,120,62]) (ts := fin)
      (r := ⟨[],_,.always⟩) (.head _) (by simp)
      (.chars (ps := [60]) (ts := input [120,62] ++ fin) rfl ?_) rfl .done
    refine Derivation.call (part := input [120]) (ts := input [62] ++ fin)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.chars (ps := [62]) (ts := fin) rfl .done)
    iterate 3 refine Derivation.call (part := input [120]) (ts := input [62] ++ fin)
                (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .char rfl .done
  · refine Derivation.call (part := []) (ts := fin) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.chars (ps := [41]) (ts := plus ++ afterGroup) rfl .done)
    exact Derivation.call (part := []) (ts := fin) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done

def pattern (active : Bool) :
    Parse (web active) .Pattern (arguments false false active) (input source) := by
  iterate 2 refine Derivation.call (part := sample) (ts := []) (r := ⟨[],_,.always⟩)
              (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := sample) (ts := [])
    (r := ⟨[],[.call .Alternative params,.call .Term params],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := groupInput ++ plus) (ts := afterGroup)
    (r := ⟨[],[.call .Alternative params,.call .Term params],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (termClass _ rfl)
  exact Derivation.call (part := []) (ts := sample)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl (termGroup _ rfl)

theorem patternOrdered (active : Bool) : ordered (pattern active) := by
  simp only [pattern,termClass,termGroup,repeatPlus,ordered,and_true]
  repeat' first | apply And.intro | exact groupTerm _ rfl | exact groupAtom _ rfl
                | exact classTerm _ rfl | exact classAtom _ rfl | exact True.intro
                | exact fun h => Bool.noConfusion h
  classPriorities

theorem passesEarlyErrors (active : Bool) :
    (root (pattern active)).contains .GroupName = true ∧
    countLeftCapturingParensWithin (root (pattern active)) = 1 ∧
    validPattern true (root (pattern active)) = true := by
  cases active <;> decide +kernel

theorem firstPass : accepted true false false false source (root (pattern false)) :=
  ⟨1,pattern false,ordered_recursively _ (patternOrdered false),rfl,rfl,(passesEarlyErrors false).2.2⟩

/-- Both passes use the actual Pattern goal, changing the explicit
NamedCaptureGroups argument exactly as required by Annex B. The
ClassAtomNoDash call inside the class omits that argument each time. -/
theorem secondPass : accepted true false false true source (root (pattern true)) :=
  ⟨1,pattern true,ordered_recursively _ (patternOrdered true),rfl,rfl,(passesEarlyErrors true).2.2⟩

/-- The pinned grammar accepts `(?<x>)+[\k]+`. Node rejects this pattern.
Supplying +NamedCaptureGroups at the missing reference would block
the class escape, as shown below. -/
theorem literalPattern :
    ParsePattern true source false false (some (root (pattern true))) := by
  refine ⟨_,firstPass,?_⟩
  have active := (passesEarlyErrors false).1
  simp only [active,ite_true]
  exact secondPass

theorem explicitNamedBlocked (env : Env) (tail rest : Grammar.Stream) :
    ¬Derives (web true) env [.call .ClassAtomNoDash [.pass .UnicodeMode,.on .NamedCaptureGroups]]
      (slashK ++ tail) rest := classAtomK rfl

theorem omittedNamedAccepted (env : Env) (bmp : env .UnicodeMode = false) (tail : Grammar.Stream) :
    ∃ d : Derivation (web true) (productions (web true)) env
      [.call .ClassAtomNoDash [.pass .UnicodeMode]] (slashK ++ tail) tail,
      ordered d :=
  (class_atom_iff (active := true) env [.pass .UnicodeMode] bmp tail).mpr rfl

/-- Tilde notation at the class reference preserves the entire subtree.
This includes the parameter environments used for static semantics. -/
theorem explicitOffEquivalent :
    ∃ (p : Parse (web true) .ClassAtomNoDash [.off .UnicodeMode] slashK)
      (q : Parse (web true) .ClassAtomNoDash
        [.off .UnicodeMode,.off .NamedCaptureGroups] slashK),
      ordered p ∧ ordered q ∧ root p = root q := by
  let p : Parse (web true) .ClassAtomNoDash [.off .UnicodeMode] slashK :=
    classAtomOff _ [.off .UnicodeMode] rfl rfl []
  have ok : ordered p := classAtomOrdered (active := true) _ [.off .UnicodeMode] rfl rfl []
  obtain ⟨q,eq,priority⟩ := same_spelling p false (fun _ => rfl)
  exact ⟨p,q,ok,priority.mpr ok,eq.symm⟩

end Checks.PatternParameters
