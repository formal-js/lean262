module

public import Ecma262.RegExp.Reader.Escape.Mixed.Encoding
public import Ecma262.Grammar.Notation.Terminals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed
open Grammar PatternGrammar

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

structure Context where
  annex : Bool
  unicode : Bool
  sets : Bool
  main : (annex && !unicode) = false

namespace Context

abbrev cfg (k : Context) := config k.annex k.unicode true 0
abbrev flags (k : Context) := arguments k.unicode k.sets true
abbrev env (k : Context) := bindArgs k.cfg (fun _ => false) k.flags
abbrev pass := [Argument.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]
abbrev atomArgs := [Argument.pass .UnicodeMode,.pass .NamedCaptureGroups]
abbrev single := [Argument.pass .UnicodeMode]
abbrev atomEnv (k : Context) := bindArgs k.cfg k.env atomArgs
abbrev charEnv (k : Context) := bindArgs k.cfg k.atomEnv single
abbrev unicodeEnv (k : Context) := bindArgs k.cfg k.charEnv single

theorem same (k : Context) : bindArgs k.cfg k.env pass = k.env := by
  obtain ⟨a,u,v,h⟩ := k
  cases u <;> cases v <;> funext p <;> cases p <;> rfl

theorem mode (k : Context) : k.unicodeEnv .UnicodeMode = k.unicode := by
  obtain ⟨a,u,v,h⟩ := k
  cases u <;> cases v <;> rfl

theorem unranked (k : Context) {nt : NT} (h : nt ≠ .RegExpUnicodeEscapeSequence)
    {env ts rule} : firstMatch k.cfg (productions k.cfg) env nt ts rule := by
  simp [firstMatch,orderedChoice,cfg,config,k.main,h]

theorem term_rules (k : Context) : productions k.cfg .Term = rulesTerm := by
  change (if k.annex && !k.unicode then rulesTerm_B else _) = _
  rw [k.main];rfl
theorem assertion_rules (k : Context) : productions k.cfg .Assertion = rulesAssertion := by
  change (if k.annex && !k.unicode then rulesAssertion_B else _) = _
  rw [k.main];rfl
theorem atom_escape_rules (k : Context) : productions k.cfg .AtomEscape = rulesAtomEscape := by
  change (if k.annex && !k.unicode then rulesAtomEscape_B else _) = _
  rw [k.main];rfl
theorem char_escape_rules (k : Context) : productions k.cfg .CharacterEscape = rulesCharacterEscape := by
  change (if k.annex && !k.unicode then rulesCharacterEscape_B else _) = _
  rw [k.main];rfl
theorem identity_rules (k : Context) : productions k.cfg .IdentityEscape = rulesIdentityEscape := by
  change (if k.annex && !k.unicode then rulesIdentityEscape_B else _) = _
  rw [k.main];rfl

private theorem oneHex {c : Config} {ρ ts rest p}
    (d : Derives c ρ [.call .HexDigit []] (input [p] ++ ts) rest) : rest = ts := by
  obtain ⟨r,part,mem,eq,_,sub,_⟩ := Notation.alternative_iff.mp d
  have width : ∃ n, r.rhs = [.chars [n]] := by
    change r ∈ rulesHexDigit at mem
    simp only [rulesHexDigit,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨_,rfl⟩
  obtain ⟨n,rhs⟩ := width
  rw [rhs] at sub
  obtain ⟨ps,h,m⟩ := Notation.chars_iff.mp sub
  rcases ps with _|⟨x,_|⟨y,ys⟩⟩ <;> simp [input] at m h
  exact h.2.symm

private theorem fourHex {c : Config} {ρ ts rest a b x y}
    (d : Derives c ρ [.call .Hex4Digits []] (input [a,b,x,y] ++ ts) rest) : rest = ts := by
  obtain ⟨r,_,mem,_,_,sub,_⟩ := Notation.alternative_iff.mp d
  change r ∈ rulesHex4Digits at mem
  simp only [rulesHex4Digits,List.mem_singleton] at mem
  subst r
  obtain ⟨mid,h₁,tail⟩ := (Chart.Body.cons_iff _).mp sub
  cases oneHex (p := a) (ts := input [b,x,y] ++ ts) h₁
  obtain ⟨mid,h₂,tail⟩ := (Chart.Body.cons_iff _).mp tail
  cases oneHex (p := b) (ts := input [x,y] ++ ts) h₂
  obtain ⟨mid,h₃,tail⟩ := (Chart.Body.cons_iff _).mp tail
  cases oneHex (p := x) (ts := input [y] ++ ts) h₃
  exact oneHex (p := y) (ts := ts) tail

/-- Before a non-surrogate escape, the higher-priority productions
require a leading or trailing surrogate. Each consumes four digits, so
none can use digits from the following term in its MV test. -/
private theorem prior {c : Config} {env : Env} {p : CodePoint}
    (last : p = 56 ∨ p = 57) (suffix : Grammar.Stream) {nt : NT} {rest : List Atom}
    (kind : nt = .HexLeadSurrogate ∨ nt = .HexTrailSurrogate) :
    ¬ matchesRule c (productions c) env (input [117,50,48,50,p] ++ suffix)
      ⟨[(.UnicodeMode,true)],[.chars [117],.call nt []] ++ rest,.always⟩ := by
  rintro ⟨_,_,_,_,_,d⟩
  obtain ⟨_,first,tail⟩ := (Chart.Body.cons_iff _).mp d
  obtain ⟨ps,eq,nums⟩ := Notation.chars_iff.mp first
  rcases ps with _|⟨x,_|⟨y,z⟩⟩ <;> simp [input] at nums eq
  rw [← eq.2] at tail
  obtain ⟨_,one,_⟩ := (Chart.Body.cons_iff _).mp tail
  obtain ⟨r,part,mem,split,_,sub,cond⟩ := Notation.alternative_iff.mp one
  rcases kind with rfl|rfl
  · change r ∈ rulesHexLeadSurrogate at mem
    simp only [rulesHexLeadSurrogate,List.mem_singleton] at mem
    subst r
    cases fourHex (a := 50) (b := 48) (x := 50) (y := p) (ts := suffix) sub
    have same : part = input [50,48,50,p] := List.append_cancel_right split.symm
    subst part
    rcases last with rfl|rfl <;> contradiction
  · change r ∈ rulesHexTrailSurrogate at mem
    simp only [rulesHexTrailSurrogate,List.mem_singleton] at mem
    subst r
    cases fourHex (a := 50) (b := 48) (x := 50) (y := p) (ts := suffix) sub
    have same : part = input [50,48,50,p] := List.append_cancel_right split.symm
    subst part
    rcases last with rfl|rfl <;> contradiction

theorem unicode_order (k : Context) {p : CodePoint} (last : p = 56 ∨ p = 57)
    (suffix : Grammar.Stream) :
    firstMatch k.cfg (productions k.cfg) k.unicodeEnv .RegExpUnicodeEscapeSequence
      (input [117,50,48,50,p] ++ suffix) rulesRegExpUnicodeEscapeSequence[3] := by
  intro _
  refine ⟨rulesRegExpUnicodeEscapeSequence.take 3,rulesRegExpUnicodeEscapeSequence.drop 4,rfl,?_⟩
  intro r mem
  change r ∈ [rulesRegExpUnicodeEscapeSequence[0],rulesRegExpUnicodeEscapeSequence[1],
    rulesRegExpUnicodeEscapeSequence[2]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact prior (nt := .HexLeadSurrogate) (rest := [.chars [92,117],.call .HexTrailSurrogate []])
      last suffix (.inl rfl)
  · exact prior (nt := .HexLeadSurrogate) (rest := []) last suffix (.inl rfl)
  · exact prior (nt := .HexTrailSurrogate) (rest := []) last suffix (.inr rfl)

theorem bmp_order (k : Context) (bmp : k.unicode = false) (ts : Grammar.Stream) :
    firstMatch k.cfg (productions k.cfg) k.unicodeEnv .RegExpUnicodeEscapeSequence
      ts rulesRegExpUnicodeEscapeSequence[4] := by
  intro _
  refine ⟨rulesRegExpUnicodeEscapeSequence.take 4,rulesRegExpUnicodeEscapeSequence.drop 5,rfl,?_⟩
  intro r mem
  have on : (.UnicodeMode,true) ∈ r.conditions := by
    change r ∈ [rulesRegExpUnicodeEscapeSequence[0],rulesRegExpUnicodeEscapeSequence[1],
      rulesRegExpUnicodeEscapeSequence[2],rulesRegExpUnicodeEscapeSequence[3]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> exact .head _
  intro yes
  exact Bool.noConfusion ((k.mode.trans bmp).symm.trans (yes.1 _ _ on))

end Context
end Ecma262.RegExp.Reader.Respell.Mixed
