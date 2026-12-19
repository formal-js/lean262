module

public import Ecma262.RegExp.Reader.Escape.Mixed.Build

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed
open Grammar PatternGrammar Context

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def operand (p : CodePoint) : Shape :=
  if p.val = 46 then .token [46]
  else if p.val = 94 ∨ p.val = 36 then .anchor [p.val] else .literal (some p.val)

def early (k : Context) (root node : Node) :=
  node.fold fun n below => validPatternNode k.annex k.sets root 0 n && below.all id

def locations (node : Node) :=
  node.fold (α := List Nat → List LocatedNode) fun n below path =>
    let here := if n.symbol == some .GroupSpecifier then [LocatedNode.mk n path] else []
    here ++ below.zipIdx.flatMap fun (child,i) => child (path ++ [i])

structure Clean (k : Context) (node : Node) : Prop where
  counted : countLeftCapturingParensWithin node = 0
  free : ∀ path, locations node path = []
  valid : ∀ root, early k root node = true

structure Represents (k : Context) (node : Node) (s : Shape) : Prop extends Clean k node where
  meaning : ∀ root path, (describe root k.annex node path).map Subtype.val = some s

abbrev Term (k : Context) (p : CodePoint) (xs : Source) :=
  ∃ node, Builds k k.env [.call .Term pass] xs [node] ∧ Represents k node (operand p)

variable {k : Context} {p : CodePoint} {xs : Source}

def terms (k : Context) (nt : NT) (xs : Source) (children : List Node) : Node :=
  .production .Term (input xs) k.env [.production nt (input xs) k.env children]

theorem term (k : Context) (nt : NT) (children : List Node)
    (ruleMem : ⟨[],[.call nt pass],.always⟩ ∈ rulesTerm)
    (atom : Builds k k.env [.call nt pass] xs [.production nt (input xs) k.env children]) :
    Builds k k.env [.call .Term pass] xs [terms k nt xs children] := by
  have inner : Single k k.env .Term pass xs [.production nt (input xs) k.env children] := by
    refine wrap [.call nt pass] (by rw [k.term_rules];exact ruleMem) (by decide) ?_
    rw [k.same]
    exact atom
  unfold Single prod at inner
  rw [k.same] at inner
  exact inner

theorem through (k : Context) (nt : NT) (children : List Node)
    (inner : Single k k.env nt pass xs children) :
    Builds k k.env [.call nt pass] xs [.production nt (input xs) k.env children] := by
  unfold Single prod at inner
  rw [k.same] at inner
  exact inner

theorem raw_atom (k : Context) (p : CodePoint) (plain : [p.val] ∉ SyntaxCharacter) :
    Term k p [p] := by
  let children := [basic .SourceCharacter [p] [.terminal (input [p])]]
  let ch := basic .PatternCharacter [p] children
  have read : Single k k.env .Atom pass [p] [ch] := by
    refine wrap [.call .PatternCharacter []] (.head _) (by decide) ?_
    change Single k (bindArgs k.cfg k.env pass) .PatternCharacter [] [p] children
    refine rule ⟨[],[.call .SourceCharacter []],.exclude SyntaxCharacter⟩ (.head _) (by simp)
      ?_ (fun _ => k.unranked (by decide)) (sourceChar k baseEnv p)
    change (!SyntaxCharacter.contains [p.val]) = true
    simp [plain]
  have lit : operand p = .literal (some p.val) := by
    simp [SyntaxCharacter] at plain
    simp [operand,plain]
  refine ⟨terms k .Atom [p] [ch],
    term k .Atom [ch] (.tail _ (.head _)) (through k .Atom [ch] read),
    ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
  intro root path
  rw [lit]
  rfl

theorem plain (k : Context) (p : CodePoint) (ok : Simple p.val) : Term k p [p] := by
  by_cases dot : p.val = 46
  · have e : p = 46 := Fin.ext dot
    subst p
    let ch := [Node.terminal (input [46])]
    refine ⟨terms k .Atom [46] ch,term k .Atom ch (.tail _ (.head _))
      (through k .Atom ch ?_),⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩⟩
    exact wrap [.chars [46]] (.tail _ (.head _)) (by decide) (termChars [46])
  by_cases anchor : p.val = 94 ∨ p.val = 36
  · let ch := [Node.terminal (input [p])]
    refine ⟨terms k .Assertion [p] ch,term k .Assertion ch (.head _)
      (through k .Assertion ch ?_),⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
    · refine wrap [.chars [p.val]] ?_ (by decide) (termChars [p])
      rw [k.assertion_rules]
      rcases anchor with h|h
      · rw [h]; exact .head _
      · rw [h]; exact .tail _ (.head _)
    · intro root path
      rw [operand,ite_eq_right dot,ite_eq_left anchor];rfl
  apply raw_atom
  simp [Simple] at ok
  simp [SyntaxCharacter];grind

abbrev charNode (k : Context) (ps : Source) (children : List Node) :=
  prod k k.atomEnv .CharacterEscape single ps children

abbrev escChildren (k : Context) (ps : Source) (children : List Node) :=
  [Node.terminal (input [92]),prod k k.env .AtomEscape atomArgs ps [charNode k ps children]]

theorem escapedTerm (k : Context) (ps : Source) (children : List Node)
    (read : Single k k.atomEnv .CharacterEscape single ps children) :
    Builds k k.env [.call .Term pass] (92 :: ps) [terms k .Atom (92 :: ps) (escChildren k ps children)] := by
  apply term k .Atom _ (.tail _ (.head _))
  apply through
  refine wrap [.chars [92],.call .AtomEscape atomArgs] (.tail _ (.tail _ (.head _))) (by decide) ?_
  rw [k.same]
  refine Builds.plus (termChars [92]) ?_
  exact wrap [.call .CharacterEscape single] (by rw [k.atom_escape_rules]; exact .tail _ (.tail _ (.head _)))
    (by decide) read

theorem slash (k : Context) : Term k 47 [92,47] := by
  by_cases u : k.unicode = true
  · let id := prod k k.charEnv .IdentityEscape single [47] [.terminal (input [47])]
    refine ⟨_,escapedTerm k [47] [id] ?_,⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩⟩
    refine wrap [.call .IdentityEscape single] (by rw [k.char_escape_rules];decide)
      (by decide) ?_
    refine rule ⟨[(.UnicodeMode,true)],[.chars [47]],.always⟩
      (by rw [k.identity_rules];exact .tail _ (.head _)) ?_ rfl
      (fun _ => k.unranked (by decide)) (termChars [47])
    rintro p b mem; obtain ⟨⟩ := List.mem_singleton.mp mem
    exact k.mode.trans u
  · let id := prod k k.charEnv .IdentityEscape single [47]
      [basic .SourceCharacter [47] [.terminal (input [47])]]
    refine ⟨_,escapedTerm k [47] [id] ?_,⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩⟩
    refine wrap [.call .IdentityEscape single] (by rw [k.char_escape_rules];decide)
      (by decide) ?_
    refine rule ⟨[(.UnicodeMode,false)],[.call .SourceCharacter []],.nonContinue⟩
      (by rw [k.identity_rules];exact .tail _ (.tail _ (.head _))) ?_ rfl
      (fun _ => k.unranked (by decide)) (sourceChar k k.unicodeEnv 47)
    rintro p b mem; obtain ⟨⟩ := List.mem_singleton.mp mem
    exact k.mode.trans (Bool.eq_false_iff.mpr u)

theorem controlTerm (k : Context) (letter : CodePoint) (allowed : letter = 110 ∨ letter = 114) :
    Term k (if letter = 110 then 10 else 13) [92,letter] := by
  let ch := basic .ControlEscape [letter] [.terminal (input [letter])]
  refine ⟨_,escapedTerm k [letter] [ch] ?_,?_⟩
  · refine wrap [.call .ControlEscape []] (by rw [k.char_escape_rules];exact .head _)
      (by decide) ?_
    refine wrap [.chars [letter.val]] ?_ (by decide) (termChars [letter])
    change _ ∈ rulesControlEscape
    rcases allowed with rfl|rfl <;> decide
  · rcases allowed with rfl|rfl <;> exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩

theorem unicodeTerm (k : Context) (last : CodePoint) (ok : last = 56 ∨ last = 57) :
    Term k (if last = 56 then 8232 else 8233) (92 :: 117 :: quad last) := by
  let node := prod k k.charEnv .RegExpUnicodeEscapeSequence single (117 :: quad last) (quadChildren k last)
  refine ⟨_,escapedTerm k (117 :: quad last) [node] ?_,?_⟩
  · exact wrap [.call .RegExpUnicodeEscapeSequence single]
      (by rw [k.char_escape_rules];decide) (by decide) (readEscape k ok)
  · unfold node quadChildren
    split <;> rcases ok with rfl|rfl <;> exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩

theorem escaped_term (k : Context) (p : CodePoint) (h : Simple p.val) : Term k p (chunk p) := by
  unfold chunk
  split
  · rename_i slashChar; rw [show p = 47 from Fin.ext slashChar]
    exact slash k
  · rename_i lf; rw [show p = 10 from Fin.ext lf]
    exact controlTerm k 110 (.inl rfl)
  · rename_i cr; rw [show p = 13 from Fin.ext cr]
    exact controlTerm k 114 (.inr rfl)
  · rename_i ls; rw [show p = 8232 from Fin.ext ls]
    exact unicodeTerm k 56 (.inl rfl)
  · rename_i ps; rw [show p = 8233 from Fin.ext ps]
    exact unicodeTerm k 57 (.inr rfl)
  · exact plain k p h

end Ecma262.RegExp.Reader.Respell.Mixed
