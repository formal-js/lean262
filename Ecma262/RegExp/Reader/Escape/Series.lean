module

public import Ecma262.RegExp.Reader.Escape.Ready

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Slashes
open Grammar PatternGrammar

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private abbrev cfg := config false false true 0
private abbrev args := arguments false false true
private abbrev pass := [Argument.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]
private abbrev env := bindArgs cfg (fun _ => false) args
private theorem same : bindArgs cfg env pass = env := by funext p; cases p <;> rfl

def chunk (escaped : Bool) : Source := if escaped then [92,47] else [47]
def sequence (escaped : Bool) (n : Nat) : Source := (List.replicate n (chunk escaped)).flatten

theorem snoc (e : Bool) (n : Nat) :
    sequence e (n+1) = sequence e n ++ chunk e := by
  simp [sequence,List.replicate_succ']

private def readTerm (e : Bool) (tail : Grammar.Stream) : Chart.D cfg env [.call .Term pass] (input (chunk e) ++ tail) tail := by
  refine Derivation.call (part := input (chunk e)) (ts := tail) (r := rulesTerm[1])
    (by exact List.getElem_mem ..) (by simp [rulesTerm]) ?_ rfl .done
  cases e
  · refine Derivation.call (part := input [47]) (ts := tail) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [47]) (ts := tail) (r := ⟨[],_,_⟩)
      (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [47]) (ts := tail) (r := ⟨[],_,_⟩)
      (.head _) (by simp) (.char rfl .done) rfl .done
  · refine Derivation.call (part := input [92,47]) (ts := tail) (r := rulesAtom[2])
      (by exact List.getElem_mem ..) (by simp [rulesAtom]) ?_ rfl .done
    refine .chars (ps := [92]) (ts := input [47] ++ tail) rfl ?_
    refine Derivation.call (part := input [47]) (ts := tail) (r := rulesAtomEscape[2])
      (by exact List.getElem_mem ..) (by simp [rulesAtomEscape]) ?_ rfl .done
    refine Derivation.call (part := input [47]) (ts := tail) (r := rulesCharacterEscape[5])
      (by exact List.getElem_mem ..) (by simp [rulesCharacterEscape]) ?_ rfl .done
    refine Derivation.call (part := input [47]) (ts := tail) (r := rulesIdentityEscape[2])
      (by exact List.getElem_mem ..) ?_ ?_ rfl .done
    · simp only [rulesIdentityEscape,List.getElem_cons_succ,List.getElem_cons_zero,List.mem_singleton]
      rintro _ _ ⟨⟩; rfl
    exact Derivation.call (part := input [47]) (ts := tail) (r := ⟨[],_,_⟩)
      (.head _) (by simp) (.char rfl .done) rfl .done

def term (e : Bool) : Node := (readTerm e []).forest.headD (.terminal [])

private theorem term_tree (e : Bool) (tail : Grammar.Stream) : (readTerm e tail).forest = [term e] := by
  cases e <;> rfl

private theorem term_order (e : Bool) (tail : Grammar.Stream) : ordered (readTerm e tail) := by
  cases e <;> simp [readTerm,ordered,firstMatch,orderedChoice,cfg,config]

def alt (e : Bool) : Nat → Node
  | 0 => .production .Alternative [] env []
  | n+1 => .production .Alternative (input (sequence e (n+1))) env [alt e n,term e]

private theorem stitch (d : Chart.D cfg env [.call .Alternative pass] ts rest)
    (f : Chart.D cfg env [.call .Term pass] rest finish)
    (a : ordered d) (b : ordered f) :
    ∃ sub : Chart.D cfg env [.call .Alternative pass,.call .Term pass] ts finish,
      ordered sub ∧ sub.forest = d.forest ++ f.forest := by
  cases d with
  | call rule on sub check next =>
    cases next
    refine ⟨.call rule on sub check f,?_,rfl⟩
    exact ⟨a.1,a.2.1,b⟩

private theorem alt_read (e : Bool) (n : Nat) (tail : Grammar.Stream) :
    ∃ d : Chart.D cfg env [.call .Alternative pass] (input (sequence e n) ++ tail) tail,
      ordered d ∧ d.forest = [alt e n] := by
  induction n generalizing tail with
  | zero =>
    refine ⟨Derivation.call (part := []) (ts := tail) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done,?_,?_⟩
    · simp [ordered,firstMatch,orderedChoice,cfg,config]
    · simp only [alt,Derivation.forest,same]
  | succ n ih =>
    obtain ⟨prior,ok,tree⟩ := ih (input (chunk e) ++ tail)
    let rhs : List Atom := [.call .Alternative pass,.call .Term pass]
    have inner : ∃ d : Chart.D cfg (bindArgs cfg env pass) rhs (input (sequence e (n+1)) ++ tail) tail,
        ordered d ∧ d.forest = [alt e n,term e] := by
      rw [same,snoc,show input (sequence e n ++ chunk e) = input (sequence e n) ++ input (chunk e)
        from List.map_append,List.append_assoc]
      obtain ⟨sub,ordered,actual⟩ := stitch prior (readTerm e tail) ok (term_order e tail)
      exact ⟨sub,ordered,by rw [actual,tree,term_tree]; rfl⟩
    obtain ⟨sub,good,actual⟩ := inner
    refine ⟨Derivation.call (part := input (sequence e (n+1))) (ts := tail) (r := ⟨[],rhs,.always⟩)
      (.tail _ (.head _)) (by simp) sub rfl .done,?_,?_⟩
    · simp [ordered,firstMatch,orderedChoice,cfg,config]; exact good
    · simp only [alt,Derivation.forest,same,actual]

def pattern (e : Bool) (n : Nat) : Node :=
  let ts := input (sequence e n)
  .production .Pattern ts env [.production .Disjunction ts env [alt e n]]

private theorem parse_raw (e : Bool) (n : Nat) :
    ∃ d : Parse cfg .Pattern args (input (sequence e n)), ordered d ∧ root d = pattern e n := by
  let ts := input (sequence e n)
  have h : ∃ d : Chart.D cfg (bindArgs cfg env pass) [.call .Alternative pass] (ts ++ []) [],
      ordered d ∧ d.forest = [alt e n] := by
    rw [same]
    exact alt_read e n []
  obtain ⟨d,ok,tree⟩ := h
  let sub : Chart.D cfg env [.call .Disjunction pass] (ts ++ []) [] :=
    .call (part := ts) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) d rfl .done
  let result : Parse cfg .Pattern args (ts ++ []) :=
    .call (part := ts) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) sub rfl .done
  have goal : ∃ d : Parse cfg .Pattern args (ts ++ []), ordered d ∧ root d = pattern e n := by
    refine ⟨result,?_,?_⟩
    · simp [result,sub,ordered,firstMatch,orderedChoice,cfg,config]; exact ok
    · have head : root result = .production .Pattern (ts ++ []) env sub.forest := rfl
      rw [head]
      simp only [sub,Derivation.forest,tree,same,List.append_nil]
      rfl
  rw [List.append_nil] at goal
  exact goal

private def check (root : Node) (node : Node) :=
  node.fold fun n below => validPatternNode false false root 0 n && below.all id

private def locations (node : Node) :=
  node.fold (α := List Nat → List LocatedNode) fun n below path =>
    let here := if n.symbol == some .GroupSpecifier then [LocatedNode.mk n path] else []
    here ++ below.zipIdx.flatMap fun (child,i) => child (path ++ [i])

private theorem count_alt (e : Bool) (n : Nat) : countLeftCapturingParensWithin (alt e n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + ([countLeftCapturingParensWithin (alt e n),countLeftCapturingParensWithin (term e)] : List Nat).sum = 0
    rw [ih]
    cases e <;> rfl

theorem count (e : Bool) (n : Nat) : countLeftCapturingParensWithin (pattern e n) = 0 := by
  change 0 + ([0 + [countLeftCapturingParensWithin (alt e n)].sum] : List Nat).sum = 0
  rw [count_alt]
  rfl

private theorem locations_alt (e : Bool) (n : Nat) (path : List Nat) :
    locations (alt e n) path = [] := by
  induction n generalizing path with
  | zero => rfl
  | succ n ih =>
    change locations (alt e n) (path ++ [0]) ++ (locations (term e) (path ++ [1]) ++ []) = []
    rw [ih]
    cases e <;> rfl

theorem names (e : Bool) (n : Nat) : namedGroups (pattern e n) = some [] := by
  have none : locatedNodes .GroupSpecifier (pattern e n) = [] := by
    change (locations (alt e n) [0,0] ++ []) ++ [] = []
    rw [locations_alt]; rfl
  rw [namedGroups,none]
  rfl

private theorem check_alt (e : Bool) (n : Nat) (root : Node) : check root (alt e n) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (true && [check root (alt e n),check root (term e)].all id) = true
    rw [ih]
    cases e <;> rfl

theorem valid (e : Bool) (n : Nat) : validPattern false (pattern e n) = true := by
  have group : validGroupNames (pattern e n) = true := by
    rw [validGroupNames,names]
    rfl
  have nodes : check (pattern e n) (pattern e n) = true := by
    change (true && [true && [check (pattern e n) (alt e n)].all id].all id) = true
    rw [check_alt]; rfl
  have counted := count e n
  unfold validPattern
  simp only [pattern] at *
  simp only [counted,group]
  exact nodes

theorem parses (e : Bool) (n : Nat) :
    ParsePattern false (sequence e n) false false (some (pattern e n)) := by
  obtain ⟨d,ok,eq⟩ := parse_raw e n
  exact ⟨0,d,ordered_recursively d ok,eq,(count _ _).symm,valid _ _⟩

def chain : Nat → Shape
  | 0 => .empty
  | n+1 => .sequence (chain n) (.literal (some 47))

private theorem alt_shape (root : Node) (e : Bool) (n : Nat) (path : List Nat) :
    (describe root false (alt e n) path).map Subtype.val = some (chain n) := by
  induction n generalizing path with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,found,same⟩ := Option.map_eq_some_iff.mp (ih (path ++ [0]))
    -- Unfold the single Alternative case definitionally. Rewriting with the
    -- equation lemmas of describe would realize its whole match splitter.
    change Option.map Subtype.val ((describe root false (alt e n) (path ++ [0])).bind fun x =>
      (describe root false (term e) (path ++ [1])).bind fun y =>
        (some ⟨Shape.sequence x.val y.val,_⟩ :
          Option {s : Shape // Describes root false (alt e (n+1)) path s})) = _
    rw [found,chain,←same]
    cases e <;> rfl

theorem shape_eq (e : Bool) (n : Nat) : shape false (pattern e n) = some (chain n) := by
  obtain ⟨x,found,same⟩ := Option.map_eq_some_iff.mp (alt_shape (pattern e n) e n [0,0])
  unfold shape
  -- Unfold the Pattern and Disjunction cases definitionally, as in alt_shape.
  change Option.map Subtype.val
    (((describe (pattern e n) false (alt e n) [0,0]).bind fun c =>
      (some ⟨c.val,_⟩ : Option {s : Shape // Describes (pattern e n) false
        (.production .Disjunction (input (sequence e n)) env [alt e n]) [0] s})).bind
      fun c => (some ⟨c.val,_⟩ :
        Option {s : Shape // Describes (pattern e n) false (pattern e n) [] s})) = _
  rw [found,← same]
  rfl

private theorem chain_compiles (n : Nat) (rec : Record .bmp) :
    ∃ matcher, (chain n).denote rec .forward = some matcher := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨matcher,h⟩ := ih
    rw [chain,Shape.denote,h]
    exact ⟨matchSequence matcher (literalMatcher rec 47),rfl⟩

theorem compiles (e : Bool) (n : Nat) (rec : Record .bmp) :
    ∃ matcher, compile (pattern e n) false rec = some matcher := by
  obtain ⟨matcher,h⟩ := chain_compiles n rec
  obtain ⟨x,_,same⟩ := Option.map_eq_some_iff.mp (shape_eq e n)
  refine ⟨compilePattern rec matcher,?_⟩
  rw [compile,compileSubpattern,x.property rec .forward,same,h]
  rfl

end Ecma262.RegExp.Reader.Respell.Slashes
