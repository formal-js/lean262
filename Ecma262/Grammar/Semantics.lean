module

public import Ecma262.Grammar.Names
public import Ecma262.Grammar.Unicode

@[expose] public section

namespace Ecma262.Grammar
structure Config where
  annexB : Bool := false
  moduleGoal : Bool := false
  strict : Bool := false
  unicodePattern : Bool := false
  namedCaptures : Bool := false
  captureCount : Nat := 0

structure Token where
  text : List CodePoint
  lineBefore : Bool := false
  leading : List CodePoint := []
abbrev Stream := List Token
def input (ps : List CodePoint) : Stream := ps.map fun p => ⟨[p], false, []⟩
def spelling (ts : Stream) := ts.flatMap fun t => t.text.map Fin.val

inductive Argument where | on (p : Param) | off (p : Param) | pass (p : Param)
abbrev Env := Param → Bool

/-- A parameter must be supplied on this reference. In particular, the
Annex B BMP grammar introduces NamedCaptureGroups on ClassAtomNoDash
without supplying it at the three ClassAtom and NonemptyClassRangesNoDash
call sites. The Pattern goal flag does not propagate across those sites. -/
def bindArgs (_c : Config) (ρ : Env) (args : List Argument) : Env := fun p =>
  match args.find? (fun a => match a with
    | .on q | .off q | .pass q => decide (q = p)) with
  | some (.on _) => true
  | some (.off _) => false
  | some (.pass _) => ρ p
  | none => false

inductive Class where | any | idStart | idContinue | space | lead | trail

def Class.accepts (k : Class) (p : CodePoint) : Bool :=
  match k with
  | .any => true
  | .idStart => ID_Start p.val
  | .idContinue => ID_Continue p.val
  | .space => [32,160,5760,8239,8287,12288].contains p.val || decide (8192 ≤ p.val ∧ p.val ≤ 8202)
  | .lead => decide (55296 ≤ p.val ∧ p.val < 56320)
  | .trail => decide (56320 ≤ p.val ∧ p.val < 57344)

inductive Look where
  | word (choices : List (List Nat))
  | noLT

def sameLine : Stream → Bool | [] => true | t :: _ => !t.lineBefore

/-- Lookahead words are whole tokens in syntactic productions. For code
point streams the only multi-point lookahead class consists of double punctuators. -/
def ahead : List Look → Stream → Bool
  | [], _ => true
  | .noLT :: more, ts => sameLine ts && ahead more ts
  | .word _ :: _, [] => false
  | .word choices :: more, t :: ts =>
    choices.contains (t.text.map Fin.val) && ahead more ts

inductive Atom where
  | chars (text : List Nat)
  | word (text : List Nat)
  | char (k : Class)
  | noLT
  | look (positive : Bool) (alts : List (List Look))
  | call (nt : NT) (args : List Argument)
  | token (nt : NT) (args : List Argument)
  | opt (a : Atom)

inductive Condition where
  | always | exclude (words : List (List Nat)) | nonContinue
  | validPoint | invalidPoint | lead | trail | nonSurrogate | capture

def numeralValue (base : Nat) (text : List Nat) : Nat :=
  text.foldl (fun n d => base * n + (if d ≤ 57 then d-48 else if d ≤ 70 then d-55 else d-87)) 0

def Condition.holds (c : Config) (text : List Nat) : Condition → Bool
  | .always => true
  | .exclude ws => !ws.contains text
  | .nonContinue => !(text.any ID_Continue)
  | .validPoint => decide (numeralValue 16 text ≤ 1114111)
  | .invalidPoint => decide (1114111 < numeralValue 16 text)
  | .lead => decide (55296 ≤ numeralValue 16 text ∧ numeralValue 16 text < 56320)
  | .trail => decide (56320 ≤ numeralValue 16 text ∧ numeralValue 16 text < 57344)
  | .nonSurrogate => decide (numeralValue 16 text < 55296 ∨ 57344 ≤ numeralValue 16 text)
  | .capture => decide (numeralValue 10 text ≤ c.captureCount)

structure Rule where
  conditions : List (Param × Bool)
  rhs : List Atom
  check : Condition

/-- Least finite derivation relation. Indices are the parameter assignment,
remaining symbols, input stream, and unconsumed suffix, in that order. -/
inductive Derivation (c : Config) (g : NT → List Rule) :
    Env → List Atom → Stream → Stream → Type where
  | done : Derivation c g ρ [] ts ts
  | chars (h : ps.map Fin.val = text) (next : Derivation c g ρ body ts rest) :
      Derivation c g ρ (.chars text :: body) (input ps ++ ts) rest
  | word (h : t.text.map Fin.val = text) (next : Derivation c g ρ body ts rest) :
      Derivation c g ρ (.word text :: body) (t :: ts) rest
  | char (h : k.accepts p) (next : Derivation c g ρ body ts rest) :
      Derivation c g ρ (.char k :: body) (⟨[p],false,[]⟩ :: ts) rest
  | noLT (h : sameLine ts) (next : Derivation c g ρ body ts rest) :
      Derivation c g ρ (.noLT :: body) ts rest
  | look (h : alts.any (fun a => ahead a ts) = b) (next : Derivation c g ρ body ts rest) :
      Derivation c g ρ (.look b alts :: body) ts rest
  | skip (next : Derivation c g ρ body ts rest) :
      Derivation c g ρ (.opt a :: body) ts rest
  | take (next : Derivation c g ρ (a :: body) ts rest) :
      Derivation c g ρ (.opt a :: body) ts rest
  | call (rule : r ∈ g nt)
      (enabled : ∀ p b, (p,b) ∈ r.conditions → bindArgs c ρ args p = b)
      (sub : Derivation c g (bindArgs c ρ args) r.rhs (part ++ ts) ts)
      (check : r.check.holds c (spelling part))
      (next : Derivation c g ρ body ts rest) :
      Derivation c g ρ (.call nt args :: body) (part ++ ts) rest
  | token (sub : Derivation c g ρ [.call nt args] (input t.text) [])
      (next : Derivation c g ρ body ts rest) :
      Derivation c g ρ (.token nt args :: body) (t :: ts) rest

theorem Derivation.suffix (h : Derivation c g ρ body ts rest) : ∃ part, ts = part ++ rest := by
  induction h with
  | done => exact ⟨[], rfl⟩
  | chars _ _ ih | call _ _ _ _ _ _ ih =>
    obtain ⟨xs,rfl⟩ := ih; exact ⟨_ ++ xs, (List.append_assoc ..).symm⟩
  | char _ _ ih | word _ _ ih | token _ _ _ ih =>
    obtain ⟨xs,rfl⟩ := ih; exact ⟨_ :: xs, rfl⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih | take _ ih => exact ih
theorem spelling_append (a b : Stream) : spelling (a ++ b) = spelling a ++ spelling b := by
  simp [spelling]

end Ecma262.Grammar
