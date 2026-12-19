module

public import Ecma262.Grammar.Summary.Index
public import Ecma262.Grammar.Notation.OneOf
public import Ecma262.RegExp.AnnexAudit.Recursive

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Summary.Surrogates
open RegExp.PatternGrammar RegExp.PatternGrammar.Priority

set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

/-- Four actual hexadecimal source characters with the MV postcondition
used for HexLeadSurrogate or HexTrailSurrogate. -/
structure Four (ds : Source) (check : Condition) : Prop where
  width : ds.length = 4
  digits : ∀ p ∈ ds, [p.val] ∈ HexDigit
  value : ∀ c, check.holds c (ds.map Fin.val) = true

variable {c : Config} {ρ : Env} {ts rest : Stream} {body : List Atom} {ds xs ys : Source}
  {P : Request → Prop} {nt : NT} {k : Condition}

private def Able (c : Config) (P : Request → Prop) (ρ : Env) (body : List Atom)
    (ts rest : Stream) : Prop :=
  ∃ d : Derivation c (productions c) ρ body ts rest, obeys P d

private theorem hex {p : CodePoint} (mem : [p.val] ∈ HexDigit)
    (tail : Able c P ρ body ts rest) :
    Able c P ρ (.call .HexDigit [] :: body) (input [p] ++ ts) rest := by
  obtain ⟨d,done⟩ := tail
  have part : (⟨[],[.chars [p.val]],.always⟩ : Rule) ∈ productions c .HexDigit := by
    change _ ∈ Notation.rows .chars HexDigit
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  refine ⟨.call (part := input [p]) part (by simp) (.chars (ps := [p]) rfl .done) rfl d,?_⟩
  rw [obeys.eq_def]
  refine ⟨?_,True.intro,done⟩
  intro bad
  simp [orderedChoice] at bad

private theorem quad (ok : Four ds k) :
    Able c P ρ [.call .Hex4Digits []] (input ds ++ ts) ts := by
  have len := ok.width
  obtain ⟨a,b,u,v,rfl⟩ : ∃ a b u v, ds = [a,b,u,v] := by
    rcases ds with _|⟨a,_|⟨b,_|⟨u,_|⟨v,_|⟨w,z⟩⟩⟩⟩⟩ <;> simp_all
  obtain ⟨d,valid⟩ := hex (c := c) (P := P) (ρ := bindArgs c ρ [])
    (ok.digits a (by simp)) (hex (ok.digits b (by simp))
      (hex (ok.digits u (by simp)) (hex (ok.digits v (by simp))
        (show Able _ _ _ [] ts ts from ⟨.done,True.intro⟩))))
  refine ⟨.call (part := input [a,b,u,v]) (ts := ts) (.head _) (by simp) d rfl .done,?_⟩
  rw [obeys.eq_def]
  refine ⟨?_,valid,True.intro⟩
  intro bad
  simp [orderedChoice] at bad

private theorem unit (ok : Four ds k)
    (kind : productions c nt = [⟨[],[.call .Hex4Digits []],k⟩])
    (unordered : orderedChoice c nt = false) (tail : Able c P ρ body ts rest) :
    Able c P ρ (.call nt [] :: body) (input ds ++ ts) rest := by
  obtain ⟨d,valid⟩ := quad (c := c) (P := P) (ρ := bindArgs c ρ []) (ts := ts) ok
  obtain ⟨e,done⟩ := tail
  refine ⟨.call (r := ⟨[],[.call .Hex4Digits []],k⟩) (part := input ds) (by rw [kind]; exact .head _)
    (by simp) d ?_ e,?_⟩
  · rw [Notation.spelling_input]
    exact ok.value c
  · rw [obeys]
    refine ⟨?_,valid,done⟩
    intro bad; rw [unordered] at bad; contradiction

def pair : Rule := ⟨[(.UnicodeMode,true)],[.chars [117],.call .HexLeadSurrogate [],
  .chars [92,117],.call .HexTrailSurrogate []],.always⟩

def prefixInput (xs ys : Source) (tail : Stream) :=
  input [117] ++ (input xs ++ (input [92,117] ++ (input ys ++ tail)))

private theorem body_match (hi : Four xs .lead) (lo : Four ys .trail) (tail : Stream) :
    Able c P ρ pair.rhs (prefixInput xs ys tail) tail := by
  obtain ⟨u,uo⟩ := unit (nt := .HexTrailSurrogate) (c := c) (ρ := ρ) (P := P) lo rfl
    (by simp [orderedChoice]) (show Able _ _ _ [] tail tail from ⟨.done,True.intro⟩)
  obtain ⟨v,vo⟩ := unit (nt := .HexLeadSurrogate) (c := c) (ρ := ρ) (P := P) hi rfl
    (by simp [orderedChoice]) (body := [.chars [92,117],.call .HexTrailSurrogate []])
    (ts := input [92,117] ++ (input ys ++ tail)) ⟨.chars (ps := [92,117]) rfl u,uo⟩
  exact ⟨.chars (ps := [117]) rfl v,vo⟩

private theorem pair_enabled (on : ρ .UnicodeMode = true) :
    ∀ a b, (a,b) ∈ pair.conditions → ρ a = b := by
  intro a b mem
  simp only [pair,List.mem_singleton,Prod.mk.injEq] at mem
  obtain ⟨rfl,rfl⟩ := mem
  exact on

private theorem available (on : ρ .UnicodeMode = true) (hi : Four xs .lead)
    (lo : Four ys .trail) (tail : Stream) :
    contender c P ρ (prefixInput xs ys tail) pair := by
  obtain ⟨d,ok⟩ := body_match (c := c) (P := P) (ρ := ρ) hi lo tail
  exact ⟨pair_enabled on,input [117] ++ input xs ++ input [92,117] ++ input ys,tail,
    by simp [prefixInput],rfl,d,ok⟩

theorem head (c : Config) :
    (productions c .RegExpUnicodeEscapeSequence).head? = some pair ∧
    (rows .RegExpUnicodeEscapeSequence).head? = some pair := ⟨rfl,rfl⟩

/-- Starting at this u, with four lead digits immediately followed
by a backslash, u and four trail digits, the paired alternative is
the unique eligible rule. No assumption about the remaining source is
needed. This is the recursive competitor test used by ParsePattern. -/
theorem nearest (on : ρ .UnicodeMode = true) (hi : Four xs .lead)
    (lo : Four ys .trail) (tail : Stream) (r : Rule) :
    eligible c ⟨.RegExpUnicodeEscapeSequence,ρ,prefixInput xs ys tail,r⟩ ↔ r = pair := by
  rw [eligible_iff]
  constructor
  · intro accepted
    obtain ⟨pre,post,split,none⟩ := accepted (by rfl)
    have first := (head c).1
    change productions c .RegExpUnicodeEscapeSequence = pre ++ r :: post at split
    rw [split] at first
    cases pre with
    | nil => exact Option.some.inj first
    | cons p ps =>
      have eq : p = pair := Option.some.inj first
      subst p
      exact False.elim (none pair (.head _) (available on hi lo tail))
  · rintro rfl _
    exact ⟨[],rulesRegExpUnicodeEscapeSequence.tail,rfl,by simp⟩

/-- The paired match exists with precisely the indicated suffix. -/
theorem paired {args : List Argument} (on : bindArgs c ρ args .UnicodeMode = true)
    (hi : Four xs .lead) (lo : Four ys .trail) (tail : Stream) :
    ∃ d : Derivation c (productions c) ρ [.call .RegExpUnicodeEscapeSequence args]
          (prefixInput xs ys tail) tail, recursivelyOrdered d := by
  let part := input [117] ++ input xs ++ input [92,117] ++ input ys
  have split : prefixInput xs ys tail = part ++ tail := by simp [part,prefixInput]
  have raw := body_match (c := c) (P := eligible c) (ρ := bindArgs c ρ args) hi lo tail
  have first := (nearest (c := c) on hi lo tail pair).mpr rfl
  rw [split] at raw first ⊢
  obtain ⟨d,ok⟩ := raw
  refine ⟨.call (part := part) (ts := tail) (r := pair) (.head _) (pair_enabled on)
    d rfl .done,?_⟩
  unfold recursivelyOrdered
  rw [obeys.eq_def]
  exact ⟨fun _ => first,ok,True.intro⟩

end Ecma262.Grammar.Summary.Surrogates
