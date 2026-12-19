module

public import Ecma262.Runtime.LiteralBounds.Proofs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralBounds.Pattern
open Grammar RegExp RegExp.PatternGrammar

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def points (n : Nat) : Source := List.replicate n 0x10000

theorem length (n : Nat) : (points n).length = n := List.length_replicate
theorem encoded (n : Nat) : width (points n) = 2*n := supplementary n _ (by decide)

private theorem right (n : Nat) : input (points (n+1)) = input (points n) ++ input [0x10000] := by
  simp only [points,List.replicate_succ',input,List.map_append]

private abbrev cfg := config false true true 0
private abbrev params := PatternGrammar.arguments true false true
private abbrev args := [Argument.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]
private abbrev env := bindArgs cfg (fun _ => false) params
private abbrev D := Derivation cfg (productions cfg)
private abbrev pass (e : Env) := bindArgs cfg e args

private def groups (tree : Node) : List Nat → List LocatedNode :=
  tree.fold (α := List Nat → List LocatedNode) fun node below path =>
    let here := if node.symbol == some NT.GroupSpecifier then [LocatedNode.mk node path] else []
    here ++ below.zipIdx.flatMap fun (child,i) => child (path ++ [i])

private def good (p tree : Node) : Bool :=
  tree.fold fun t below => validPatternNode false false p 0 t && below.all id

private structure Clean (tree : Node) : Prop where
  captures : countLeftCapturingParensWithin tree = 0
  free : ∀ path, groups tree path = []
  valid : ∀ root, good root tree = true

private def term (e : Env) (rest : Grammar.Stream) : D e [.call .Term args] (input [0x10000] ++ rest) rest := by
  refine Derivation.call (part := input [0x10000]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [0x10000]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [0x10000]) (ts := rest) (r := ⟨[],_,_⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [0x10000]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := 0x10000) rfl .done) rfl .done

private def termTree (e : Env) : Node := .production .Term (input [0x10000]) (pass e)
  [.production .Atom (input [0x10000]) (pass (pass e))
    [.production .PatternCharacter (input [0x10000]) (fun _ => false)
      [.production .SourceCharacter (input [0x10000]) (fun _ => false) [.terminal (input [0x10000])]]]]

private theorem term_tree (e rest) : (term e rest).forest = [termTree e] := rfl

private theorem clean_add {child : Node} (e : Env) (h : Clean child) (ts : Grammar.Stream) :
    Clean (.production .Alternative ts (pass e) [child,termTree (pass e)]) := by
  constructor
  · change 0 + [countLeftCapturingParensWithin child,0].sum = 0
    rw [h.captures]; rfl
  · intro path
    change groups child (path ++ [0]) ++ ([] : List LocatedNode) = []
    rw [h.free]; rfl
  · intro p
    change (true && [good p child,true].all id) = true
    rw [h.valid]; rfl

private theorem alternative (n : Nat) (e : Env) :
    ∃ tree, Clean tree ∧ ∀ {body rest finish} (next : D e body rest finish), ordered next →
      ∃ d : D e (.call .Alternative args :: body) (input (points n) ++ rest) finish,
        ordered d ∧ d.forest = tree :: next.forest := by
  induction n generalizing e with
  | zero =>
    refine ⟨.production .Alternative [] (pass e) [],⟨rfl,fun _ => rfl,fun _ => rfl⟩,?_⟩
    intro body rest finish next ok
    exact ⟨Derivation.call (part := []) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl next,by simp [ordered,firstMatch,orderedChoice,cfg,config]; exact ok,rfl⟩
  | succ n ih =>
    obtain ⟨child,clean,build⟩ := ih (pass e)
    refine ⟨.production .Alternative (input (points (n+1))) (pass e) [child,termTree (pass e)],clean_add e clean _,?_⟩
    intro body rest finish next ok
    have inside : ∃ sub : D (pass e) [.call .Alternative args,.call .Term args]
        (input (points (n+1)) ++ rest) rest, ordered sub ∧ sub.forest = [child,termTree (pass e)] := by
      rw [right,List.append_assoc]
      obtain ⟨sub,o,f⟩ := build (term (pass e) rest) (by
        simp [term,ordered,firstMatch,orderedChoice,cfg,config])
      exact ⟨sub,o,by rw [f,term_tree]⟩
    obtain ⟨sub,o,f⟩ := inside
    refine ⟨Derivation.call (part := input (points (n+1))) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) sub rfl next,by simp [ordered,firstMatch,orderedChoice,cfg,config]; exact ⟨o,ok⟩,?_⟩
    change Node.production .Alternative (input (points (n+1))) (pass e) sub.forest :: next.forest = _
    rw [f]

private def wrapped (ts : Grammar.Stream) (child : Node) :=
  Node.production .Pattern ts env [.production .Disjunction ts (pass env) [child]]

private theorem clean_root {child : Node} (h : Clean child) (ts : Grammar.Stream) :
    Clean (wrapped ts child) := by
  constructor
  · change 0 + [0 + [countLeftCapturingParensWithin child].sum].sum = 0
    rw [h.captures]; rfl
  · intro path
    change (groups child (path ++ [0] ++ [0]) ++ []) ++ [] = []
    rw [h.free]; rfl
  · intro p
    change (true && [true && [good p child].all id].all id) = true
    rw [h.valid]; rfl

private theorem valid (ts : Grammar.Stream) (child : Node) (h : Clean (wrapped ts child)) :
    validPattern false (wrapped ts child) = true := by
  let tree := wrapped ts child
  have no : locatedNodes .GroupSpecifier tree = [] := h.free []
  have named : validGroupNames tree = true := by simp [validGroupNames,namedGroups,no]
  change (if (decide (countLeftCapturingParensWithin tree < 2^32 - 1) && validGroupNames tree)
    then tree.fold (fun t below =>
      validPatternNode false false tree (countLeftCapturingParensWithin tree) t && below.all id) else false) = true
  rw [named,show countLeftCapturingParensWithin tree = 0 from h.captures]
  exact h.valid tree

theorem parsed (n : Nat) : ∃ tree, ParsePattern false (points n) true false (some tree) := by
  obtain ⟨child,clean,build⟩ := alternative n (pass env)
  let ts := input (points n)
  have inside : ∃ sub : D (pass env) [.call .Alternative args] (ts ++ []) [],
      ordered sub ∧ sub.forest = [child] := by
    exact build .done True.intro
  obtain ⟨sub,o,f⟩ := inside
  have parse : ∃ d : Parse cfg .Pattern params ts, ordered d ∧ root d = wrapped ts child := by
    rw [← List.append_nil ts]
    refine ⟨Derivation.call (part := ts) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp)
      (Derivation.call (part := ts) (ts := []) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done) rfl .done,?_,?_⟩
    · exact sub
    · simp [ordered,firstMatch,orderedChoice,cfg,config]; exact o
    · change Node.production .Pattern (ts ++ []) env [.production .Disjunction ts (pass env) sub.forest] = _
      rw [f,List.append_nil]; rfl
  obtain ⟨d,ok,eq⟩ := parse
  have h := clean_root clean ts
  exact ⟨_,0,d,ordered_recursively _ ok,eq,h.captures.symm,valid ts child h⟩

private abbrev Lex := Derivation {} (productions {}) (fun _ => false)

private def next (rest : Grammar.Stream) :
    Lex [.call .RegularExpressionChar []] (input [0x10000] ++ rest) rest := by
  iterate 2
    refine Derivation.call (part := input [0x10000]) (ts := rest)
      (r := ⟨[],_,_⟩) (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [0x10000]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.char (p := 0x10000) rfl .done) rfl .done

private theorem chars (n : Nat) {body rest finish} (tail : Lex body rest finish) :
    Nonempty (Lex (.call .RegularExpressionChars [] :: body) (input (points n) ++ rest) finish) := by
  induction n generalizing body rest finish with
  | zero =>
    exact ⟨Derivation.call (part := []) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl tail⟩
  | succ n ih =>
    have sub : Nonempty (Lex [.call .RegularExpressionChars [],.call .RegularExpressionChar []]
        (input (points (n+1)) ++ rest) rest) := by
      rw [right,List.append_assoc]
      exact ih (next rest)
    obtain ⟨d⟩ := sub
    exact ⟨Derivation.call (part := input (points (n+1))) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) d rfl tail⟩

private def unicodeFlag : Lex [.call .RegularExpressionFlags []] (input [117]) [] := by
  refine Derivation.call (part := input [117]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := []) (ts := input [117]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl ?_
  refine Derivation.call (part := input [117]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [117]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char rfl .done) rfl .done

def source (n : Nat) := [47] ++ points (n+1) ++ [47,117]

theorem literal (n : Nat) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (input (source n)),
      literalText (root d) = some (points (n+1),[117]) ∧
      isValidRegularExpressionLiteral false (root d) := by
  let rhs : List Grammar.Atom := [.chars [47],.call .RegularExpressionBody [],
    .chars [47],.call .RegularExpressionFlags []]
  let ts := input (source n)
  let endPart := input [47,117]
  obtain ⟨more⟩ := chars n (rest := endPart) .done
  have inside : Nonempty (Lex [.call .RegularExpressionFirstChar [],.call .RegularExpressionChars []]
      (input (points (n+1)) ++ endPart) endPart) := by
    rw [points,List.replicate_succ]
    refine ⟨Derivation.call (part := input [0x10000]) (ts := input (points n) ++ endPart)
      (r := ⟨[],_,_⟩) (.head _) (by simp) ?_ rfl more⟩
    refine Derivation.call (part := input [0x10000]) (ts := input (points n) ++ endPart)
      (r := ⟨[],_,_⟩) (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [0x10000]) (ts := input (points n) ++ endPart)
      (r := ⟨[],_,_⟩) (.head _) (by simp) (.char (p := 0x10000) rfl .done) rfl .done
  obtain ⟨body⟩ := inside
  have structureOf : ∃ sub : Lex rhs (ts ++ []) [],
      sub.forest = [.terminal (input [47]),
        .production .RegularExpressionBody (input (points (n+1))) (fun _ => false) body.forest,
        .terminal (input [47])] ++ unicodeFlag.forest := by
    have eq : ts ++ [] = input [47] ++ (input (points (n+1)) ++ endPart) := by
      simp only [ts,source,endPart,input,List.map_append,List.append_assoc,List.append_nil]
    rw [eq]
    exact ⟨Derivation.chars (ps := [47]) (ts := input (points (n+1)) ++ endPart) rfl
      (Derivation.call (part := input (points (n+1))) (ts := endPart) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) body rfl (.chars (ps := [47]) (ts := input [117]) rfl unicodeFlag)),rfl⟩
  obtain ⟨sub,f⟩ := structureOf
  have lex : ∃ d : Parse {} .RegularExpressionLiteral [] ts,
      root d = Node.production .RegularExpressionLiteral ts (fun _ => false) sub.forest := by
    rw [f,← List.append_nil ts]
    exact ⟨Derivation.call (part := ts) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) sub rfl .done,by rw [← f]; rfl⟩
  obtain ⟨d,h⟩ := lex
  have txt : literalText (root d) = some (points (n+1),[117]) := by
    rw [h,f]
    change (show Option (Source × Source) from do
      guard (true && true)
      let ps := sourceText (input (points (n+1)))
      guard (!ps.isEmpty && sourceText (input (source n)) == [47] ++ ps ++ [47] ++ [117])
      return (ps,[117])) = _
    have nonempty : (points (n+1)).isEmpty = false := by rw [points,List.replicate_succ]; rfl
    simp [Ecma262.Grammar.sourceText_input,nonempty,source,guard]
  obtain ⟨tree,ok⟩ := parsed (n+1)
  exact ⟨d,txt,_,_,txt,rfl,tree,rfl,ok⟩

end Ecma262.Runtime.LiteralBounds.Pattern
