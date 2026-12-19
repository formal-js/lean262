module

public import Ecma262.RegExp.PatternSyntaxAudit.Execution
public import Ecma262.RegExp.PatternSyntaxAudit.Early
public import Ecma262.RegExp.PatternSyntaxAudit.Transport
public import Ecma262.RegExp.Reader

@[expose] public section

namespace Ecma262.RegExp.PatternSyntaxAudit
open Grammar PatternGrammar

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {a b u v named : Bool} {src : Source} {tree : Node}

namespace Unicode

theorem change_host (b : Bool) (p : accepted a true v named src tree) :
    accepted b true v named src tree := by
  obtain ⟨count,d,ordered,rfl,captures,valid⟩ := p
  obtain ⟨e,eq,nested⟩ := transport b (Priority.eligible (cfg a named count)) d rfl
  have same : root e = root d := by
    rw [Reader.root_forest,Reader.root_forest] at eq
    exact (List.cons.inj eq).1
  refine ⟨count,e,?_,same,captures,?_⟩
  · unfold recursivelyOrdered
    rw [eligible_eq b a]
    exact nested.mpr ordered
  · have aligned := modes (fun _ => rfl) d
    obtain ⟨_,shape⟩ := root_shape d
    rw [shape] at aligned valid ⊢
    obtain ⟨bound,names,good⟩ := (valid_iff _).mp valid
    refine (valid_iff _).mpr ⟨bound,names,?_⟩
    intro y sub
    have tests := good y sub
    have eqV : bindArgs (config a true named count) (fun _ => false)
        (arguments true v named) .UnicodeSetsMode = v := by cases v <;> cases named <;> rfl
    rw [eqV] at tests ⊢
    rw [←test_eq b (aligned _ sub)]
    exact tests

/-- Agreement for the *same parse tree*, including its grammar parameters,
capture count, recursive priorities and early errors. -/
theorem accepted_iff (a b v named : Bool) (src : Source) (tree : Node) :
    accepted a true v named src tree ↔ accepted b true v named src tree :=
  ⟨change_host b,change_host a⟩

theorem success_iff (a b : Bool) (unicode : u || v) (src : Source) (tree : Node) :
    success a src u v tree ↔ success b src u v tree := by
  simp only [success,unicode,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false]
  split
  · rfl
  · exact accepted_iff ..

/-- Neither u nor v permits the Annex B extensions, including when a
syntax error is the result. Supplying both flags always rejects. -/
theorem parse_iff (a b : Bool) (unicode : u || v) (src : Source) (result : Option Node) :
    ParsePattern a src u v result ↔ ParsePattern b src u v result := by
  cases result with
  | some tree => exact success_iff a b unicode src tree
  | none => exact not_congr (exists_congr (success_iff a b unicode src))

theorem both (web : Bool) (src : Source) :
    ParsePattern web src true true result ↔ result = none := by
  cases result <;> simp [ParsePattern,success]

end Unicode

/-- Every successful ParsePattern result comes from a real pass in
the selected mode. Only BMP web patterns may have a first pass with
named references disabled. -/
theorem pass (ok : ParsePattern a src u v (some tree)) :
    (u && v) = false ∧ ∃ named, accepted a (u || v) v named src tree ∧
      (named = false → a = true ∧ u = false ∧ v = false ∧ tree.contains .GroupName = false) := by
  change success a src u v tree at ok
  unfold success at ok
  split at ok
  · contradiction
  next no =>
    refine ⟨Bool.eq_false_iff.mpr no,?_⟩
    split at ok
    next yes =>
      simp at yes
      obtain ⟨rfl,rfl,rfl⟩ := yes
      obtain ⟨first,parsed,result⟩ := ok
      split at result
      · exact ⟨true,result,by simp⟩
      next absent =>
        subst tree
        exact ⟨false,parsed,fun _ => ⟨rfl,rfl,rfl,Bool.eq_false_iff.mpr absent⟩⟩
    · exact ⟨true,ok,by simp⟩

theorem aligned (ok : ParsePattern a src u v (some tree)) : Every (Aligned a (u || v) v) tree := by
  obtain ⟨_,_,h,_⟩ := pass ok
  exact accepted_modes h (fun on => by simp [on])

theorem checks (ok : ParsePattern a src u v (some tree)) :
    countLeftCapturingParensWithin tree < 2^32 - 1 ∧ validGroupNames tree = true ∧
    Every (fun y => validPatternNode a v tree (countLeftCapturingParensWithin tree) y = true) tree := by
  obtain ⟨_,_,h,_⟩ := pass ok
  refine ⟨?_,accepted_checks h⟩
  obtain ⟨_,_,_,_,_,valid⟩ := h
  have := Reader.capture_bound valid
  unfold Reader.maxCaptures at this
  omega

/-- The web-only nonterminals occur exclusively in BMP web patterns. -/
theorem web_only (ok : ParsePattern a src u v (some tree))
    (visit : Below tree (.production nt ts env xs))
    (ext : nt ∈ [NT.QuantifiableAssertion,.ExtendedAtom,.InvalidBracedQuantifier,
      .ExtendedPatternCharacter,.ClassControlLetter,.LegacyOctalEscapeSequence,
      .SourceCharacterIdentityEscape]) :
    a = true ∧ u = false ∧ v = false := by
  have good := aligned ok _ visit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ext
  rcases ext with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact (show (a && !(u || v)) = true → a = true ∧ u = false ∧ v = false from by simp) good.1

theorem sets_only (ok : ParsePattern a src u v (some tree))
    (visit : Below tree (.production nt ts env xs))
    (ext : nt ∈ [NT.ClassSetExpression,.ClassUnion,.ClassIntersection,.ClassSubtraction,
      .ClassSetRange,.ClassSetOperand,.NestedClass,.ClassStringDisjunction,
      .ClassStringDisjunctionContents,.ClassString,.NonEmptyClassString,
      .ClassSetCharacter,.ClassSetReservedPunctuator]) :
    u = false ∧ v = true := by
  have good := aligned ok _ visit
  have flag : v = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ext
    rcases ext with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact good.1
  have no := (pass ok).1
  exact ⟨by simpa [flag] using no,flag⟩

theorem read_iff (web : Bool) (src : Source) (u v : Bool) (budget : Nat) :
    (Reader.totalRead web src u v budget).val.isSome = true ↔
      ∃ tree, ParsePattern web src u v (some tree) := by
  generalize Reader.totalRead web src u v budget = answer
  rcases answer with ⟨_|tree,h⟩
  · exact ⟨fun bad => by contradiction,fun good => (h good).elim⟩
  · exact ⟨fun _ => ⟨_,h⟩,fun _ => rfl⟩

/-- A change of search budget is permitted independently on either
host. This theorem compares acceptance, not choice among witnesses. -/
theorem read_unicode (a b : Bool) (unicode : u || v) (src : Source) (x y : Nat) :
    (Reader.totalRead a src u v x).val.isSome = (Reader.totalRead b src u v y).val.isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [read_iff,read_iff]
  exact exists_congr (fun _ => Unicode.parse_iff a b unicode src _)

namespace Unicode

theorem literal (a b : Bool) (body flags : Source) (result : Option Node)
    (unicode : flags.contains 117 || flags.contains 118) :
    literalPattern a body flags result ↔ literalPattern b body flags result := by
  unfold literalPattern
  exact and_congr Iff.rfl (parse_iff a b unicode _ _)

theorem literal_valid (a b : Bool) (literalNode : Node)
    (read : literalText literalNode = some (body,flags))
    (unicode : flags.contains 117 || flags.contains 118) :
    isValidRegularExpressionLiteral a literalNode ↔ isValidRegularExpressionLiteral b literalNode := by
  constructor
  · rintro ⟨_,_,eq,good,t,ok⟩
    cases Option.some.inj (read.symm.trans eq)
    exact ⟨_,_,read,good,t,(literal a b _ _ _ unicode).mp ok⟩
  · rintro ⟨_,_,eq,good,t,ok⟩
    cases Option.some.inj (read.symm.trans eq)
    exact ⟨_,_,read,good,t,(literal a b _ _ _ unicode).mpr ok⟩

theorem literal_error (a b : Bool) (literalNode : Node)
    (read : literalText literalNode = some (body,flags))
    (unicode : flags.contains 117 || flags.contains 118) :
    literalEarlyError a literalNode ↔ literalEarlyError b literalNode := by
  have available : readable literalNode = true := by
    simp only [readable,read,patternInRange,unicode,Bool.true_or,Bool.or_true]
  rw [literal_error_iff a available,literal_error_iff b available]
  exact not_congr (literal_valid a b literalNode read unicode)

theorem mode (flags : JSString) (unicode : flags.val.contains 117 || flags.val.contains 118) :
    modeOf flags ≠ .bmp := by
  unfold modeOf
  split <;> first | contradiction | simp_all

/-- The constructor feeds the original decoded String to ParsePattern.
The same tree and result constitute a witness on either host, even if
there are several accepted witnesses for the same source. -/
theorem parsed_match (a b : Bool) (source flags : JSString)
    (unicode : flags.val.contains 117 || flags.val.contains 118)
    (tree : Node) (input : JSString) (start : Nat) (out : Option (Option MatchResult)) :
    let ps := text source (hasEitherUnicodeFlag (modeOf flags))
    let u := flags.val.contains 117
    let v := flags.val.contains 118
    (ParsePattern a ps u v (some tree) ∧
      Executable.Total.matchAt ⟨source,flags,tree,a⟩ input start = out) ↔
    (ParsePattern b ps u v (some tree) ∧
      Executable.Total.matchAt ⟨source,flags,tree,b⟩ input start = out) := by
  intro ps u v
  rw [parse_iff a b unicode,executable flags source (mode flags unicode) a b]

theorem constructor (a b : Bool) (source flags : JSString)
    (unicode : flags.val.contains 117 || flags.val.contains 118) (x y : Nat) :
    (Reader.totalParsePattern a source flags x).val.isSome =
      (Reader.totalParsePattern b source flags y).val.isSome :=
  read_unicode a b unicode _ x y

end Unicode

end Ecma262.RegExp.PatternSyntaxAudit
