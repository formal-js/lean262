module

public import Ecma262.Grammar.Lexing

@[expose] public section

namespace Ecma262.Grammar

/-- A view of the matched grammar tree. Terminals retain the original
token or sequence of code points. Nonterminals carry their matched span. -/
inductive Node where
  | terminal (span : Stream)
  | token (nt : NT) (t : Token) (lexicalChildren : List Node)
  | production (nt : NT) (span : Stream) (params : Env) (children : List Node)

def Node.span : Node → Stream
  | .terminal ts | .production _ ts _ _ => ts
  | .token _ t _ => [t]

def Node.text (n : Node) : List Nat := spelling n.span

def Derivation.forest (d : Derivation c g ρ body ts rest) : List Node :=
  match d with
  | .done => []
  | .chars (ps := ps) _ next => .terminal (input ps) :: next.forest
  | .word (t := t) _ next => .terminal [t] :: next.forest
  | .char (p := p) _ next => .terminal (input [p]) :: next.forest
  | .noLT _ next | .look _ next | .skip next | .take next => next.forest
  | .call (nt := nt) (part := part) (ρ := env) (args := actual) _ _ sub _ next =>
    .production nt part (bindArgs c env actual) sub.forest :: next.forest
  | .token (nt := nt) (t := t) sub next =>
    .token nt t sub.forest :: next.forest

theorem Derivation.forest_span (d : Derivation c g ρ body ts rest) :
    d.forest.flatMap Node.span ++ rest = ts := by
  induction d <;> simp [forest, Node.span, input, *]

/-- A syntax-directed operation can start from a derivation for exactly
one nonterminal under the actual generated grammar. -/
abbrev Parse (c : Config) (nt : NT) (args : List Argument) (tokens : Stream) :=
  Derivation c (productions c) (fun _ => false) [.call nt args] tokens []

def root (d : Parse c nt args tokens) : Node :=
  match d with
  | .call _ _ sub _ .done => .production nt tokens (bindArgs c (fun _ => false) args) sub.forest

def Node.children : Node → List Node
  | .terminal _ => []
  | .production _ _ _ children | .token _ _ children => children

def Node.symbol : Node → Option NT
  | .terminal _ => none
  | .production nt .. | .token nt .. => some nt

mutual
def Node.fold {α : Type u} (step : Node → List α → α) (node : Node) : α :=
  match node with
  | .terminal _ => step node []
  | .production _ _ _ children | .token _ _ children =>
    step node (foldChildren step children)
termination_by structural node

def Node.foldChildren {α : Type u} (step : Node → List α → α) (ns : List Node) : List α :=
  match ns with
  | [] => []
  | x :: xs => Node.fold step x :: Node.foldChildren step xs
termination_by structural ns
end

def Node.contains (nt : NT) := Node.fold (α := Bool)
  (fun node below => node.symbol == some nt || below.any id)

/-- `Node.fold` by the recursor (`foldRec_eq`). The kernel evaluates it
without the course-of-values structure of structural recursion, so a pass
over a whole tree costs about half as much; compiled code runs `Node.fold`. -/
noncomputable def Node.foldRec {α : Type u} (step : Node → List α → α) (node : Node) : α :=
  @Node.rec (fun _ => α) (fun _ => List α) (fun ts => step (.terminal ts) [])
    (fun nt t cs ih => step (.token nt t cs) ih) (fun nt s e cs ih => step (.production nt s e cs) ih)
    [] (fun _ _ ih ihs => ih :: ihs) node

theorem Node.foldRec_eq {α : Type u} (step : Node → List α → α) (node : Node) :
    node.foldRec step = node.fold step := by
  induction node using Node.rec (motive_2 := fun cs =>
      @Node.rec_1 (fun _ => α) (fun _ => List α) (fun ts => step (.terminal ts) [])
        (fun nt t cs ih => step (.token nt t cs) ih) (fun nt s e cs ih => step (.production nt s e cs) ih)
        [] (fun _ _ ih ihs => ih :: ihs) cs = Node.foldChildren step cs) with
  | terminal ts => rw [Node.fold]; rfl
  | token nt t cs ih => rw [Node.fold, ← ih]; rfl
  | production nt s e cs ih => rw [Node.fold, ← ih]; rfl
  | nil => rfl
  | cons x xs ihx ihxs => rw [Node.foldChildren, ← ihx, ← ihxs]; rfl

@[csimp] theorem Node.foldRec_eq_fold : @Node.foldRec.{u} = @Node.fold.{u} := by
  funext α step node
  exact Node.foldRec_eq step node

/-- `Node.contains` by the recursor (`containsRec_eq`). -/
noncomputable def Node.containsRec (nt : NT) := Node.foldRec (α := Bool)
  (fun node below => node.symbol == some nt || below.any id)

theorem Node.containsRec_eq (nt : NT) (tree : Node) : tree.containsRec nt = tree.contains nt :=
  Node.foldRec_eq _ tree

@[csimp] theorem Node.containsRec_eq_contains : @Node.containsRec = @Node.contains := by
  funext nt tree
  exact Node.containsRec_eq nt tree

theorem Parse.forest_eq {c : Config} {nt : NT} {args : List Argument} {ts : Stream}
    (p : Parse c nt args ts) : p.forest = [root p] := by
  cases p with
  | call _ _ _ _ next =>
    cases next
    simp only [root,List.append_nil]
    rfl

theorem Node.fold_eq {α : Type u} (node : Node) (f : Node → List α → α) :
    node.fold f = f node (node.children.map (Node.fold f)) := by
  have map (ns : List Node) : Node.foldChildren f ns = ns.map (Node.fold f) := by
    induction ns with
    | nil => rfl
    | cons x xs ih => rw [Node.foldChildren,List.map_cons,ih]
  cases node <;> simp only [Node.fold,Node.children,map,List.map_nil]

end Ecma262.Grammar
