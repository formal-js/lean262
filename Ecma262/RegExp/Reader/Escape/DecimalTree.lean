module

public import Ecma262.RegExp.Reader.Escape.Numeral

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Slashes.DecimalTree
open Grammar PatternGrammar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev c := config false false true 0
abbrev flags := arguments false false true
abbrev args := [Argument.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]
abbrev e := bindArgs c (fun _ => false) flags
abbrev pass (env : Env) := bindArgs c env args
abbrev reset (env : Env) := bindArgs c env []

def early (root : Node) (node : Node) :=
  node.fold fun n below => validPatternNode false false root 0 n && below.all id

def groups (node : Node) :=
  node.fold (α := List Nat → List LocatedNode) fun n below path =>
    let here := if n.symbol == some .GroupSpecifier then [LocatedNode.mk n path] else []
    here ++ below.zipIdx.flatMap fun (child,i) => child (path ++ [i])

structure Clean (tree : Node) : Prop where
  count : countLeftCapturingParensWithin tree = 0
  names : ∀ path, groups tree path = []
  valid : ∀ pattern, early pattern tree = true

abbrev Reads (env : Env) (nt : NT) (a : List Argument) (ps : Source) (children : List Node) :=
  ∀ {tail finish body} (next : Chart.D c env body tail finish), ordered next →
    ∃ d : Chart.D c env (.call nt a :: body) (input ps ++ tail) finish, ordered d ∧
      d.forest = .production nt (input ps) (bindArgs c env a) children :: next.forest

private theorem single_digit {p} (digit : Digit p) (env : Env) :
    Reads env .DecimalDigit [] [p] [.terminal (input [p])] := by
  have rule : ⟨[],[.chars [p.val]],.always⟩ ∈ productions c .DecimalDigit := by
    change _ ∈ rulesDecimalDigit
    simp [rulesDecimalDigit]
    unfold Digit at digit
    omega
  intro tail finish body next good
  refine ⟨.call (part := input [p]) (ts := tail) rule (by simp)
    (.chars (ps := [p]) (ts := tail) rfl .done) rfl next,?_,rfl⟩
  exact ⟨fun no => by contradiction,True.intro,good⟩

theorem digits_read {ds} (ok : Decimal ds) (env : Env) (a : List Argument) :
    ∃ nodes, Clean (.production .DecimalDigits (input ds) (bindArgs c env a) nodes) ∧
      Reads env .DecimalDigits a ds nodes := by
  induction ok generalizing env a with
  | @one p valid =>
    let inner := bindArgs c env a
    let node := Node.production .DecimalDigit (input [p]) (reset inner) [.terminal (input [p])]
    refine ⟨[node],⟨rfl,fun _ => rfl,fun _ => rfl⟩,?_⟩
    intro tail finish body next good
    obtain ⟨sub,subOk,tree⟩ := single_digit valid inner (Derivation.done (ts := tail)) True.intro
    refine ⟨.call (part := input [p]) (ts := tail) (r := ⟨[],_,.always⟩) (.head _) (by simp)
      sub rfl next,?_,?_⟩
    · simp only [ordered]; exact ⟨fun no => by contradiction,subOk,good⟩
    simp only [Derivation.forest,tree];rfl
  | @more ds p prior valid ih =>
    let inner := bindArgs c env a
    obtain ⟨children,clean,read⟩ := ih inner [.pass .Sep]
    let left := Node.production .DecimalDigits (input ds) (bindArgs c inner [.pass .Sep]) children
    let last := Node.production .DecimalDigit (input [p]) (reset inner) [.terminal (input [p])]
    refine ⟨[left,last],⟨?_,?_,?_⟩,?_⟩
    · change 0 + [countLeftCapturingParensWithin left,0].sum = 0
      rw [show countLeftCapturingParensWithin left = 0 from clean.count];rfl
    · intro path
      change groups left (path ++ [0]) ++ [] = []
      rw [show groups left _ = [] from clean.names _];rfl
    · intro pattern
      change (true && [early pattern left,true].all id) = true
      rw [show early pattern left = true from clean.valid pattern];rfl
    intro tail finish body next good
    have built : ∃ sub : Chart.D c inner [.call .DecimalDigits [.pass .Sep],.call .DecimalDigit []]
        (input (ds ++ [p]) ++ tail) tail, ordered sub ∧ sub.forest = [left,last] := by
      obtain ⟨endDigit,right,eq⟩ := single_digit valid inner (Derivation.done (ts := tail)) True.intro
      obtain ⟨sub,ok,tree⟩ := read endDigit right
      rw [show input (ds ++ [p]) = input ds ++ input [p] from List.map_append,List.append_assoc]
      exact ⟨sub,ok,by rw [tree,eq]; rfl⟩
    obtain ⟨sub,ok,tree⟩ := built
    refine ⟨.call (part := input (ds ++ [p])) (ts := tail) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) sub rfl next,?_,?_⟩
    · simp only [ordered]; exact ⟨fun no => by contradiction,ok,good⟩
    simp only [Derivation.forest,tree]

end Ecma262.RegExp.Reader.Respell.Slashes.DecimalTree
