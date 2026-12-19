module

public import Ecma262.Grammar.JSONScript.Complete
public import Ecma262.Grammar.JSONScript.Lexical
public import Ecma262.Grammar.JSONScript.Structure
public import Ecma262.Grammar.JSONScript.Number
public import Ecma262.Grammar.JSONScript.String

@[expose] public section

namespace Ecma262.Grammar.JSONScript

open Runtime.JSON

namespace Build

def node (b : Build c nt ts) (ρ : Env) (tail : Stream) : Node :=
  .production nt ts ρ (b.derive ρ tail).forest

theorem parse_forest (p : Parse c nt args ts) : p.forest = [root p] := Grammar.Parse.forest_eq p

theorem cast_forest (p : Parse c nt args ts) (eq : ts = ts') :
    (eq ▸ p : Parse c nt args ts').forest = p.forest := by cases eq; rfl

theorem root_parse (b : Build c nt ts) (args : List Argument) :
    root (b.parse args) = b.node (bindArgs c (fun _ => false) args) [] := by
  have eq := parse_forest (b.parse args)
  unfold parse at eq
  rw [cast_forest] at eq
  exact (List.cons.inj eq).1.symm

theorem lexical_forest (p : Parse c nt [] ts) (ρ : Env) :
    (lexical p ρ).forest = [root p] := by
  cases p with
  | call _ _ _ _ next =>
    cases next
    simp only [lexical,root,List.append_nil]
    rfl

theorem call_forest (b : Build c nt ts) (args : List Argument)
    (next : Derivation c (productions c) ρ rest tail final) :
    (b.call (args := args) next).forest = b.node (bindArgs c ρ args) tail :: next.forest := rfl

theorem chain_node (b : Build c nt ts)
    (rule : Rule.mk [] [.call nt args] .always ∈ productions c goal) (ρ : Env) (tail : Stream) :
    (chain rule b).node ρ tail =
      .production goal ts ρ [b.node (bindArgs c ρ args) tail] := rfl

end Build

namespace Projection

variable {c : Config} {choice : NumericText.Choice} {ts xs ys : Stream}

def read (choice : NumericText.Choice) (node : Node) : Option Script.Piece :=
  node.fold (α := Option Script.Piece) fun n below => do
    match n with
    | .terminal _ => return .terminal n.text
    | .token .. => return .value (.atom (← Script.sourceString n) (← literalValue choice false n))
    | .production nt .. => Script.combine n nt (← below.mapM id)

theorem read_prod (nt : NT) (ts : Stream) (ρ : Env) (children : List Node) :
    read choice (.production nt ts ρ children) =
      (children.mapM (read choice)).bind (Script.combine (.production nt ts ρ children) nt) := by
  have map (step : Node → List (Option Script.Piece) → Option Script.Piece)
      (nodes : List Node) :
      (Node.foldChildren step nodes).mapM id = nodes.mapM (Node.fold step) := by
    induction nodes with
    | nil => rfl
    | cons child rest ih => simp only [Node.foldChildren,List.mapM_cons,ih]; rfl
  unfold read
  simp only [Node.fold,map]
  rfl

def Maps (choice : NumericText.Choice) (b : Build c nt ts) (answer : Script.Piece) : Prop :=
  ∀ ρ tail, read choice (b.node ρ tail) = some answer

theorem read_word (t : Token) :
    read choice (.terminal [t]) = some (.terminal (t.text.map Fin.val)) := by
  change some (Script.Piece.terminal (spelling [t])) = _
  simp [spelling]

theorem pass {b : Build c nt ts} {answer : Script.Piece}
    {rule : Rule.mk [] [.call nt args] .always ∈ productions c goal}
    (combine : ∀ n, Script.combine n goal [answer] = some answer)
    (ok : Maps choice b answer) : Maps choice (Build.chain rule b) answer := by
  intro ρ tail
  rw [Build.chain_node,read_prod]
  simp [List.mapM_cons,ok _ _,combine]

theorem literal {b : Build c .Literal ts} (ok : Maps choice b (.value tree)) :
    Maps choice b.literal (.value tree) := by
  unfold Build.literal Build.unary
  iterate 6 apply pass (fun _ => rfl)
  exact ok

theorem assignment {b : Build c .UnaryExpression ts} (ok : Maps choice b (.value tree)) :
    Maps choice b.assignment (.value tree) := by
  unfold Build.assignment
  iterate 14 apply pass (fun _ => rfl)
  exact ok

theorem forest_mpr {ts ts' : Stream}
    {eq : Derivation c g ρ body ts rest = Derivation c g ρ body ts' rest}
    {d : Derivation c g ρ body ts' rest}
    (align : ts = ts') : (eq.mpr d).forest = d.forest := Ecma262.Grammar.JSONScript.Complete.forest_mpr align

theorem array {l r : Token} {left : l.text.map Fin.val = [91]} {right : r.text.map Fin.val = [93]}
    {items : Build c .ElementList ts} (ok : Maps choice items (.elements children)) :
    Maps choice (Build.array left right items) (.value (.array children)) := by
  intro ρ tail
  simp only [Build.node,Build.array]
  rw [forest_mpr (by simp),forest_mpr (by simp),forest_mpr (by simp)]
  simp only [Derivation.forest,Build.call_forest,read_prod,List.mapM_cons,read_word,left,right,ok _ _]
  rfl

theorem emptyArray {l r : Token} {left : l.text.map Fin.val = [91]}
    {right : r.text.map Fin.val = [93]} :
    Maps choice (Build.emptyArray (c := c) left right) (.value (.array [])) := by
  intro ρ tail
  simp only [Build.node,Build.emptyArray,Derivation.forest,read_prod,List.mapM_cons,read_word,left,right]
  rfl

theorem first {value : Build c .AssignmentExpression ts} (ok : Maps choice value (.value tree)) :
    Maps choice value.first (.elements [tree]) := by
  intro ρ tail
  simp only [Build.node,Build.first]
  simp only [Derivation.forest,Build.call_forest,read_prod,List.mapM_cons,ok _ _]
  rfl

theorem more {t : Token} {mark : t.text.map Fin.val = [44]}
    {items : Build c .ElementList xs} {value : Build c .AssignmentExpression ys}
    (previous : Maps choice items (.elements children)) (ok : Maps choice value (.value tree)) :
    Maps choice (items.more mark value) (.elements (children ++ [tree])) := by
  intro ρ tail
  simp only [Build.node,Build.more]
  rw [forest_mpr (by simp)]
  simp only [Derivation.forest,Build.call_forest,read_prod,List.mapM_cons,read_word,mark,previous _ _,ok _ _]
  rfl

theorem object {l r : Token} {left : l.text.map Fin.val = [123]} {right : r.text.map Fin.val = [125]}
    {members : Build c .PropertyDefinitionList ts} (ok : Maps choice members (.properties fields)) :
    Maps choice (Build.object left right members) (.value (.object fields)) := by
  intro ρ tail
  simp only [Build.node,Build.object]
  rw [forest_mpr (by simp),forest_mpr (by simp),forest_mpr (by simp)]
  simp only [Derivation.forest,Build.call_forest,read_prod,List.mapM_cons,read_word,left,right,ok _ _]
  rfl

theorem emptyObject {l r : Token} {left : l.text.map Fin.val = [123]}
    {right : r.text.map Fin.val = [125]} :
    Maps choice (Build.emptyObject (c := c) left right) (.value (.object [])) := by
  intro ρ tail
  simp only [Build.node,Build.emptyObject,Derivation.forest,read_prod,List.mapM_cons,read_word,left,right]
  rfl

theorem nextMember {t : Token} {comma : t.text.map Fin.val = [44]}
    {members : Build c .PropertyDefinitionList xs} {entry : Build c .PropertyDefinition ys}
    (previous : Maps choice members (.properties fields)) (ok : Maps choice entry (.properties pair)) :
    Maps choice (members.nextMember comma entry) (.properties (fields ++ pair)) := by
  intro ρ tail
  simp only [Build.node,Build.nextMember]
  rw [forest_mpr (by simp)]
  simp only [Derivation.forest,Build.call_forest,read_prod,List.mapM_cons,read_word,comma,previous _ _,ok _ _]
  rfl

def TokenValue (choice : NumericText.Choice) (t : Token) (nt : NT)
    (p : Parse c nt [] (input t.text)) (s : JSString) (v : Value) : Prop :=
  t.text.flatMap UTF16.encode = s.val ∧ literalValue choice false (.token nt t [root p]) = some v

theorem token_value {t : Token} {p : Parse c nt [] (input t.text)}
    (ok : TokenValue choice t nt p s v) :
    read choice (.token nt t [root p]) = some (.value (.atom s v)) := by
  have text : Script.sourceString (.token nt t [root p]) = some s := by
    simp [Script.sourceString,Node.span,sourceText,rawTokens,ok.1,fromUnits,s.property]
  simp [read,Node.fold,text,ok.2]

theorem token {t : Token} {p : Parse c nt [] (input t.text)}
    {rule : Rule.mk [] [.token nt []] .always ∈ productions c goal}
    (combine : ∀ n a, Script.combine n goal [.value a] = some (.value a))
    (ok : TokenValue choice t nt p s v) :
    Maps choice (Build.token t rule p) (.value (.atom s v)) := by
  intro ρ tail
  simp [Build.node,Build.token,Derivation.forest,Build.lexical_forest,read_prod,List.mapM_cons,
    token_value ok,combine]

theorem property {t mark : Token} {p : Parse c .StringLiteral [] (input t.text)}
    {colon : mark.text.map Fin.val = [58]} {value : Build c .AssignmentExpression ts}
    (key : TokenValue choice t .StringLiteral p s (.string k)) (ok : Maps choice value (.value tree)) :
    Maps choice (Build.property p colon value) (.properties [(k,tree)]) := by
  let lit : Build c .LiteralPropertyName [t] := Build.token t (.tail _ (.head _)) p
  let name : Build c .PropertyName [t] := Build.chain (.head _) lit
  have correct : Maps choice name (.value (.atom s (.string k))) :=
    pass (fun _ => rfl) (token (fun _ _ => rfl) key)
  intro ρ tail
  change read choice (.production .PropertyDefinition _ _
    [name.node _ _,.terminal [mark],value.node _ _]) = _
  simp only [read_prod,List.mapM_cons,correct _ _,read_word,colon,ok _ _]
  rfl

theorem negative {minus num : Token} {source raw : JSString}
    {sign : minus.text.map Fin.val = [45]} (spell : 45 :: num.text.flatMap UTF16.encode = source.val)
    (tight : num.leading = []) {part : Build c .UnaryExpression [num]}
    (ok : Maps choice part (.value (.atom raw (.number n)))) :
    Maps choice (Build.negative sign part) (.value (.atom source (.number n.unaryMinus))) := by
  intro ρ tail
  have ms : minus.text = [45] := by
    have eq : ∀ xs : Source, xs.map Fin.val = [45] → xs = [45] := by
      rintro (_ | ⟨x,xs⟩) h
      · contradiction
      · simp at h
        rw [h.2,show x = (45 : CodePoint) from Fin.ext h.1]
    exact eq _ sign
  have text (children : List Node) : Script.sourceString
      (.production .UnaryExpression [minus,num] ρ children) = some source := by
    simp [Script.sourceString,Node.span,sourceText,ms,rawTokens,tight]
    exact (JSONText.fromUnits_iff _ _).mpr spell.symm
  simp only [Build.node,Build.negative]
  simp only [Derivation.forest,Build.call_forest,read_prod,
    List.mapM_cons,read_word,sign,ok _ _]
  simp [Script.combine,text]

/- The following definitions expose the intermediate accumulator in the
runtime breadth-first traversal. A child inherits 'parentUnary' only
across one edge. -/
abbrev Entry := Node × Bool

def levels (rootNode : Node) : Bool → List (List Entry) :=
  rootNode.fold (α := Bool → List (List Entry)) fun n children parentUnary =>
    let next := n.symbol == some .UnaryExpression
    [(n,parentUnary)] :: children.foldr (fun child acc => Script.mergeLevels (child next) acc) []

abbrev SearchState := Option (Option Node) × Option Node

def step (entry : Entry) (state : SearchState) : Id (ForInStep SearchState) :=
  let unary := state.2
  match entry with
  | (node,parentUnary) =>
    match node.symbol with
    | some .UnaryExpression =>
      if parentUnary then pure (.yield (none,unary)) else pure (.yield (none,some node))
    | some .NumericLiteral => pure (.done (some unary,unary))
    | some .StringLiteral | some .BooleanLiteral | some .NullLiteral
    | some .ObjectLiteral | some .ArrayLiteral => pure (.done (some (some node),unary))
    | _ => pure (.yield (none,unary))

def find (entries : List Entry) (initial : Option Node) : Option Node := Id.run do
  let out ← forIn entries (none,initial) step
  let result := out.1
  match result with
  | some answer => return answer
  | none => return none

def found (choice : NumericText.Choice) (n : Node) (par : Bool) (prior : Option Node) :
    Option Script.Piece :=
  (find (levels n par).flatten prior).bind (read choice)

theorem found_projects {n : Node}
    (ok : found choice n false none = some (.value tree)) :
    Script.project choice n = some tree := by
  have same : find (levels n false).flatten none = Script.shallowestContainedJSONValue n := by
    unfold Script.shallowestContainedJSONValue find
    congr 3
    funext state
    cases state.1 <;> rfl
  unfold found at ok
  rw [same] at ok
  unfold Script.project
  cases eq : Script.shallowestContainedJSONValue n with
  | none => rw [eq] at ok; contradiction
  | some typed =>
    rw [eq] at ok
    change read choice typed = _ at ok
    change (do
      let .value answer ← read choice typed | none
      pure answer) = some tree
    rw [ok]
    rfl

theorem skip_terminal (s : Stream) (par : Bool) (rest : List Entry) (prior : Option Node) :
    find ((.terminal s,par) :: rest) prior = find rest prior := by simp [find,step,Node.symbol]

def ignored : NT → Bool
  | .UnaryExpression | .NumericLiteral | .StringLiteral | .BooleanLiteral
  | .NullLiteral | .ObjectLiteral | .ArrayLiteral => false
  | _ => true

theorem skip_production (skip : ignored nt = true) (span : Stream) (ρ : Env)
    (kids : List Node) (par : Bool) (rest : List Entry) (prior : Option Node) :
    find ((.production nt span ρ kids,par) :: rest) prior = find rest prior := by
  have proceed : step (.production nt span ρ kids,par) (none,prior) = pure (.yield (none,prior)) := by
    simp only [step,Node.symbol]
    split <;> first | rfl | (rename_i eq; cases eq; contradiction)
  simp [find,proceed]

theorem merge_nil (xs : List (List Entry)) : Script.mergeLevels xs [] = xs := by
  cases xs <;> rfl

theorem only (skip : ignored nt = true) (span : Stream) (ρ : Env)
    (child : Node) (par : Bool) (prior : Option Node) :
    found choice (.production nt span ρ [child]) par prior = found choice child false prior := by
  have neq : (some nt == some NT.UnaryExpression) = false := by
    have ne : nt ≠ .UnaryExpression := by rintro rfl; contradiction
    simp [ne]
  change (find ((([(Node.production nt span ρ [child],par)]) ::
    Script.mergeLevels (levels child (some nt == some NT.UnaryExpression)) []).flatten) prior).bind _ = _
  rw [merge_nil,neq,List.flatten_cons,List.singleton_append,skip_production skip]
  rfl

theorem remember (ts : Stream) (ρ : Env) (children : List Node) (par : Bool)
    (prior : Option Node) (rest : List Entry) :
    let node := Node.production .UnaryExpression ts ρ children
    find ((node,par) :: rest) prior = find rest (if par then prior else some node) := by
  cases par <;> simp [find,step,Node.symbol]

theorem unary (span : Stream) (ρ : Env) (child : Node) (par : Bool) (prior : Option Node) :
    let node := Node.production .UnaryExpression span ρ [child]
    found choice node par prior =
      found choice child true (if par then prior else some node) := by
  intro node
  change (find (([(node,par)] :: Script.mergeLevels (levels child true) []).flatten)
    prior).bind _ = _
  rw [merge_nil,List.flatten_cons,List.singleton_append]
  exact congrArg (fun x => x.bind (read choice)) (remember span ρ [child] par prior _)

theorem leading_terminal (span : Stream) (ρ : Env) (t : Token) (child : Node)
    (prior : Option Node) :
    let node := Node.production .UnaryExpression span ρ [.terminal [t],child]
    found choice node false prior = found choice child true (some node) := by
  intro node
  change (find (([(node,false)] :: Script.mergeLevels [[(.terminal [t],true)]]
    (Script.mergeLevels (levels child true) [])).flatten) prior).bind _ = _
  rw [merge_nil,List.flatten_cons,List.singleton_append]
  change (find ((Node.production .UnaryExpression span ρ [.terminal [t],child],false) :: _) _).bind _ = _
  rw [remember]
  change (find (Script.mergeLevels [[(.terminal [t],true)]] (levels child true)).flatten
    (some node)).bind _ = _
  unfold found
  cases levels child true with
  | nil => exact congrArg (fun x => x.bind (read choice)) (skip_terminal [t] true [] _)
  | cons xs xss =>
    simp [Script.mergeLevels,List.flatten_cons,skip_terminal]

def Reaches (choice : NumericText.Choice) (b : Build c nt ts) (answer : Script.Piece) : Prop :=
  ∀ ρ tail prior, found choice (b.node ρ tail) false prior = some answer

theorem transfer {b : Build c nt ts} {rule : Rule.mk [] [.call nt args] .always ∈ productions c goal}
    (skip : ignored goal = true) (ok : Reaches choice b answer) :
    Reaches choice (Build.chain rule b) answer := by
  intro ρ tail prior
  rw [Build.chain_node,only skip,ok]

theorem assignment_reaches {b : Build c .UnaryExpression ts} (ok : Reaches choice b answer) :
    Reaches choice b.assignment answer := by
  unfold Build.assignment
  iterate 14 apply transfer rfl
  exact ok

theorem unary_route {b : Build c .PrimaryExpression ts} (ρ : Env) (tail : Stream) (par : Bool)
    (prior : Option Node) :
    ∃ inner, found choice (b.unary.node ρ tail) par prior =
      found choice (b.node inner tail) false
        (if par then prior else some (b.unary.node ρ tail)) := by
  unfold Build.unary
  erw [Build.chain_node,unary]
  erw [Build.chain_node, only (nt := .UpdateExpression) rfl]
  erw [Build.chain_node, only (nt := .LeftHandSideExpression) rfl]
  erw [Build.chain_node, only (nt := .NewExpression) rfl]
  erw [Build.chain_node, only (nt := .MemberExpression) rfl]
  exact ⟨_,rfl⟩

theorem unary_reaches {b : Build c .PrimaryExpression ts} (ok : Reaches choice b answer) :
    Reaches choice b.unary answer := by
  intro ρ tail prior
  obtain ⟨inner,h⟩ := unary_route (choice := choice) (b := b) ρ tail false prior
  rw [h,ok]

theorem numeric_route {t : Token} {p : Parse c .NumericLiteral [] (input t.text)}
    {rule : Rule.mk [] [.token .NumericLiteral []] .always ∈ productions c .Literal}
    (ρ : Env) (tail : Stream) (par : Bool) (prior : Option Node) :
    let b := (Build.token t rule p).literal
    found choice (b.node ρ tail) par prior =
      (if par then prior else some (b.node ρ tail)).bind (read choice) := by
  intro b
  let primary : Build c .PrimaryExpression [t] :=
    Build.chain (.tail _ (.tail _ (.head _))) (Build.token t rule p)
  obtain ⟨inner,h⟩ := unary_route (choice := choice) (b := primary) ρ tail par prior
  change found choice (primary.unary.node ρ tail) par prior = _
  rw [h]
  unfold primary
  erw [Build.chain_node,only (nt := .PrimaryExpression) rfl]
  simp only [Build.node,Build.token,Derivation.forest,Build.lexical_forest]
  rw [only (nt := .Literal) rfl]
  simp [found,levels,Node.fold,List.flatten_cons,find,step,Node.symbol]
  rfl

theorem expression_head (b : Build c .Expression ts) (ρ : Env) (tail : Stream) :
    ∃ rows, levels (b.node ρ tail) false = [(b.node ρ tail,false)] :: rows := by
  simp only [Build.node,levels,Node.fold]
  exact ⟨_,rfl⟩

theorem cover_reaches {lp rp : Token} {left : lp.text.map Fin.val = [40]}
    {right : rp.text.map Fin.val = [41]} {b : Build c .Expression ts}
    (ok : Reaches choice b answer) : Reaches choice (b.cover left right) answer := by
  intro ρ tail prior
  simp only [Build.node,Build.cover]
  rw [forest_mpr (by simp),forest_mpr (by simp)]
  simp only [Derivation.forest,Build.call_forest]
  let env := bindArgs c ρ [.on .In,.pass .Yield,.pass .Await]
  obtain ⟨rows,shape⟩ := expression_head b env (rp :: tail)
  specialize ok env (rp :: tail) prior
  unfold found at *
  rw [shape] at ok
  change (find (([(_,false)] :: Script.mergeLevels [[(.terminal [lp],false)]]
    (Script.mergeLevels (levels (b.node env (rp :: tail)) false)
      (Script.mergeLevels [[(.terminal [rp],false)]] []))).flatten) prior).bind _ = _
  rw [shape]
  simp only [Script.mergeLevels,List.flatten_cons,List.cons_append,List.nil_append,merge_nil]
  simp [find,step,Build.node,Node.symbol] at ok ⊢
  exact ok

theorem statement_reaches {lp semi : Token} {left : lp.text.map Fin.val = [40]}
    {last : semi.text.map Fin.val = [59]} {b : Build c .Expression (lp :: ts)}
    (ok : Reaches choice b answer) : Reaches choice (b.statement left last) answer := by
  intro ρ tail prior
  simp only [Build.node,Build.statement]
  rw [forest_mpr (by simp),forest_mpr (by simp)]
  simp only [Derivation.forest,Build.call_forest]
  let env := bindArgs c ρ [.on .In,.pass .Yield,.pass .Await]
  obtain ⟨rows,shape⟩ := expression_head b env (semi :: tail)
  specialize ok env (semi :: tail) prior
  unfold found at *
  rw [shape] at ok
  change (find (([(_,false)] :: Script.mergeLevels (levels (b.node env (semi :: tail)) false)
    (Script.mergeLevels [[(.terminal [semi],false)]] [])).flatten) prior).bind _ = _
  rw [shape]
  simp only [Script.mergeLevels,List.flatten_cons,List.cons_append,List.nil_append,merge_nil]
  simp [find,step,Build.node,Node.symbol] at ok ⊢
  exact ok

theorem script_reaches {b : Build c .ExpressionStatement ts}
    (ok : Reaches choice b answer) : Reaches choice b.script answer := by
  intro ρ tail prior
  simp only [Build.script,Build.node]
  simp only [Derivation.forest,Build.call_forest]
  rw [only (nt := .Script) rfl]
  let s : Build c .Statement ts := Build.chain (.tail _ (.tail _ (.tail _ (.head _)))) b
  let item : Build c .StatementListItem ts := Build.chain (.head _) s
  let items : Build c .StatementList ts := Build.chain (.head _) item
  let body : Build c .ScriptBody ts := Build.chain (.head _) items
  have lifted : Reaches choice body answer := by
    unfold body items item s
    iterate 4 apply transfer rfl
    exact ok
  exact lifted _ _ _

theorem wrap {lp rp semi : Token} (left : lp.text.map Fin.val = [40])
    (right : rp.text.map Fin.val = [41]) (last : semi.text.map Fin.val = [59])
    {b : Build c .AssignmentExpression ts} (ok : Reaches choice b (.value tree)) :
    ∃ p : Parse c .Script [] (lp :: (ts ++ [rp,semi])), Script.project choice (root p) = some tree := by
  have castResult (xs ys : Stream) (eq : xs = ys)
      (result : ∃ p : Parse c .Script [] xs, Script.project choice (root p) = some tree) :
      ∃ p : Parse c .Script [] ys, Script.project choice (root p) = some tree := by cases eq; exact result
  apply castResult (lp :: ((ts ++ [rp]) ++ [semi])) _ (by simp)
  let grouped := (b.expression.cover left right).grouping
  let script := (grouped.unary.assignment.expression.statement left last).script
  have routes : Reaches choice script (.value tree) := by
    apply script_reaches
    apply statement_reaches
    unfold Build.expression
    apply transfer rfl
    apply assignment_reaches
    apply unary_reaches
    unfold grouped Build.grouping
    apply transfer rfl
    apply cover_reaches
    exact transfer rfl ok
  refine ⟨script.parse [],found_projects ?_⟩
  rw [Build.root_parse]
  exact routes _ _ _

def Correct (choice : NumericText.Choice) (b : Build c .AssignmentExpression ts) (tree : Tree) : Prop :=
  Maps choice b (.value tree) ∧ Reaches choice b (.value tree)

theorem primary {b : Build c .PrimaryExpression ts} (ok : Maps choice b (.value tree))
    (route : Reaches choice b (.value tree)) : Correct choice b.unary.assignment tree := by
  refine ⟨assignment ?_,assignment_reaches (unary_reaches route)⟩
  unfold Build.unary
  iterate 5 apply pass (fun _ => rfl)
  exact ok

theorem asArray {b : Build c .ArrayLiteral ts} (ok : Maps choice b (.value tree)) :
    Correct choice b.asArray tree := by
  unfold Build.asArray
  apply primary (pass (fun _ => rfl) ok)
  apply transfer rfl
  intro ρ tail prior
  simp [found,levels,Build.node,Node.fold,List.flatten_cons,find,step,Node.symbol]
  exact ok ρ tail

theorem asObject {b : Build c .ObjectLiteral ts} (ok : Maps choice b (.value tree)) :
    Correct choice b.asObject tree := by
  unfold Build.asObject
  apply primary (pass (fun _ => rfl) ok)
  apply transfer rfl
  intro ρ tail prior
  simp [found,levels,Build.node,Node.fold,List.flatten_cons,find,step,Node.symbol]
  exact ok ρ tail

theorem direct {t : Token} {p : Parse c nt [] (input t.text)}
    (rule : Rule.mk [] [.token nt []] .always ∈ productions c .Literal)
    (ok : TokenValue choice t nt p s v)
    (stop : ∀ rest prior, find ((.token nt t [root p],false) :: rest) prior = some (.token nt t [root p])) :
    Correct choice (Build.token t rule p).literal.assignment (.atom s v) := by
  unfold Build.literal
  apply primary (pass (fun _ => rfl) (token (fun _ _ => rfl) ok))
  apply transfer rfl
  intro ρ tail prior
  simp only [Build.node,Build.token,Derivation.forest,Build.lexical_forest]
  rw [only (nt := .Literal) rfl]
  simp only [found,levels,Node.fold,List.flatten_cons,List.singleton_append,stop,Option.bind_some]
  exact token_value ok

theorem positive_complete {t : Token} {p : Parse c .NumericLiteral [] (input t.text)}
    (ok : TokenValue choice t .NumericLiteral p s (.number n)) :
    ∃ b : Build c .AssignmentExpression [t], Correct choice b (.atom s (.number n)) ∧ Complete b := by
  let base : Build c .Literal [t] := Build.token t (.tail _ (.tail _ (.head _))) p
  have text : Maps choice base.literal (.value (.atom s (.number n))) :=
    literal (token (fun _ _ => rfl) ok)
  refine ⟨base.literal.assignment,⟨assignment text,assignment_reaches ?_⟩,Complete.direct rfl⟩
  intro ρ tail prior
  unfold base
  erw [numeric_route]
  exact text _ _

theorem positive {t : Token} {p : Parse c .NumericLiteral [] (input t.text)}
    (ok : TokenValue choice t .NumericLiteral p s (.number n)) :
    ∃ b : Build c .AssignmentExpression [t], Correct choice b (.atom s (.number n)) := by
  obtain ⟨b,h,_⟩ := positive_complete ok
  exact ⟨b,h⟩

theorem negative_num_complete {minus num : Token} {p : Parse c .NumericLiteral [] (input num.text)}
    {source : JSString} (sign : minus.text.map Fin.val = [45])
    (spell : 45 :: num.text.flatMap UTF16.encode = source.val) (tight : num.leading = [])
    (value : literalValue choice false (.token .NumericLiteral num [root p]) = some (.number n)) :
    ∃ b : Build c .AssignmentExpression [minus,num], Correct choice b (.atom source (.number n.unaryMinus)) ∧ Complete b := by
  let raw : JSString := ⟨num.text.flatMap UTF16.encode,by
    have bound := source.property
    rw [← spell,List.length_cons] at bound
    omega⟩
  let base : Build c .Literal [num] := Build.token num (.tail _ (.tail _ (.head _))) p
  have lit : TokenValue choice num .NumericLiteral p raw (.number n) := ⟨rfl,value⟩
  have text : Maps choice (Build.negative sign base.literal) (.value (.atom source (.number n.unaryMinus))) :=
    negative spell tight (literal (token (fun _ _ => rfl) lit))
  refine ⟨_,⟨assignment text,assignment_reaches ?_⟩,
    Complete.assignment (Complete.negative (Complete.literal (Complete.single rfl (.inl rfl))))⟩
  intro ρ tail prior
  simp only [Build.node,Build.negative]
  simp only [Derivation.forest,Build.call_forest]
  unfold base
  erw [leading_terminal,numeric_route]
  exact text ρ tail

theorem negative_num {minus num : Token} {p : Parse c .NumericLiteral [] (input num.text)}
    {source : JSString} (sign : minus.text.map Fin.val = [45])
    (spell : 45 :: num.text.flatMap UTF16.encode = source.val) (tight : num.leading = [])
    (value : literalValue choice false (.token .NumericLiteral num [root p]) = some (.number n)) :
    ∃ b : Build c .AssignmentExpression [minus,num], Correct choice b (.atom source (.number n.unaryMinus)) := by
  obtain ⟨b,h,_⟩ := negative_num_complete sign spell tight value
  exact ⟨b,h⟩

def Valid (choice : NumericText.Choice) : Parser.Token → Prop
  | .literal source (.string s) => JSONText.Quoted source s
  | .literal source value => JSONText.Bare choice source value
  | _ => True

def ValidTokens (choice : NumericText.Choice) (xs : JSONText.Tokens) : Prop :=
  ∀ x ∈ xs, Valid choice x

theorem valid_scan (scan : JSONText.Scan choice units tokens) : ValidTokens choice tokens := by
  induction scan with
  | nil => simp [ValidTokens]
  | whitespace _ _ ih => exact ih
  | punctuation mark _ ih =>
    rw [ValidTokens,List.forall_mem_cons]
    exact ⟨by cases mark <;> trivial,ih⟩
  | string body spell _ ih =>
    rw [ValidTokens,List.forall_mem_cons]
    exact ⟨⟨_,spell,body⟩,ih⟩
  | bare form _ _ ih =>
    rw [ValidTokens,List.forall_mem_cons]
    exact ⟨by cases form <;> constructor <;> assumption,ih⟩

theorem ascii (ps : Source) (us : Units) (small : ∀ u ∈ us, u.val < 128)
    (spell : ps.flatMap UTF16.encode = us) : ps.map Fin.val = us.map Fin.val := by
  induction us generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [List.flatMap_cons,UTF16.encode] at spell
      split at spell <;> simp at spell
  | cons u us ih =>
    obtain ⟨rest,rfl,tail⟩ := Quoted.ascii_head u (small _ (by simp)) spell
    rw [List.map_cons,List.map_cons,ih rest (fun x hx => small _ (List.mem_cons_of_mem _ hx)) tail]
    rfl

theorem boolean_value {t : Token} {p : Parse c .BooleanLiteral [] (input t.text)}
    (form : JSONText.Bare choice s (.boolean b)) (spell : t.text.flatMap UTF16.encode = s.val) :
    TokenValue choice t .BooleanLiteral p s (.boolean b) := by
  refine ⟨spell,?_⟩
  cases form
  · have eq := ascii _ _ (by
      change ∀ u ∈ ([116,114,117,101] : Units), u.val < 128
      simp
      decide) spell
    simp only [literalValue,eq]
    rfl
  · have eq := ascii _ _ (by
      change ∀ u ∈ ([102,97,108,115,101] : Units), u.val < 128
      simp
      decide) spell
    simp only [literalValue,eq]
    rfl

theorem atom_complete (piece : Piece c (.literal s v) ts) (form : Valid choice (.literal s v)) :
    ∃ b : Build c .AssignmentExpression ts, Correct choice b (.atom s v) ∧ Complete b := by
  cases piece with
  | null spell parsed =>
    obtain ⟨p⟩ := parsed
    exact ⟨_,direct (p := p) (.head _) ⟨spell,rfl⟩ (fun _ _ => by simp [find,step,Node.symbol]),Complete.direct rfl⟩
  | boolean spell parsed =>
    obtain ⟨p⟩ := parsed
    exact ⟨_,direct (p := p) (.tail _ (.head _)) (boolean_value form spell)
      (fun _ _ => by simp [find,step,Node.symbol]),Complete.direct rfl⟩
  | number spell parsed =>
    cases (show JSONText.Bare choice _ (.number _) from form) with
    | number syntaxForm value =>
      obtain ⟨p,ok⟩ := positive_literal c choice _ _ syntaxForm value spell parsed
      exact positive_complete (p := p) ⟨spell,ok⟩
  | negative sign spell tight _ =>
    cases (show JSONText.Bare choice _ (.number _) from form) with
    | number syntaxForm value =>
      obtain ⟨p,x,ok,rfl⟩ := negative_literal c choice _ _ syntaxForm value spell
      exact negative_num_complete (p := p) sign spell tight ok
  | string spell _ _ =>
    obtain ⟨p,_,ok⟩ := string_witness c _ _ _ form spell
    exact ⟨_,direct (p := p) (.tail _ (.tail _ (.tail _ (.head _))))
      ⟨spell,ok _ _⟩ (fun _ _ => by simp [find,step,Node.symbol]),Complete.direct rfl⟩

theorem atom (piece : Piece c (.literal s v) ts) (form : Valid choice (.literal s v)) :
    ∃ b : Build c .AssignmentExpression ts, Correct choice b (.atom s v) := by
  obtain ⟨b,h,_⟩ := atom_complete piece form
  exact ⟨b,h⟩

theorem cons_valid (valid : ValidTokens choice (x :: rest)) :
    Valid choice x ∧ ValidTokens choice rest := List.forall_mem_cons.mp valid

theorem append_valid {xs ys : JSONText.Tokens} (valid : ValidTokens choice (xs ++ ys)) :
    ValidTokens choice xs ∧ ValidTokens choice ys :=
  ⟨fun x h => valid x (List.mem_append_left _ h),fun x h => valid x (List.mem_append_right _ h)⟩

theorem entry_complete {mark : Token} (key : Piece c (.literal s (.string k)) xs)
    (form : Valid choice (.literal s (.string k))) (colon : mark.text.map Fin.val = [58])
    {value : Build c .AssignmentExpression ts} (ok : Correct choice value tree)
    (done : Complete value) :
    ∃ b : Build c .PropertyDefinition (xs ++ mark :: ts),
      Maps choice b (.properties [(k,tree)]) ∧ Complete b := by
  cases key with
  | string spell _ _ =>
    obtain ⟨p,_,valid⟩ := string_witness c _ _ _ form spell
    exact ⟨Build.property p colon value,property ⟨spell,valid _ _⟩ ok.1,Complete.property done⟩

theorem entry {mark : Token} (key : Piece c (.literal s (.string k)) xs)
    (form : Valid choice (.literal s (.string k))) (colon : mark.text.map Fin.val = [58])
    {value : Build c .AssignmentExpression ts} (ok : Correct choice value tree) :
    ∃ b : Build c .PropertyDefinition (xs ++ mark :: ts),
      Maps choice b (.properties [(k,tree)]) := by
  cases key with
  | string spell _ _ =>
    obtain ⟨p,_,valid⟩ := string_witness c _ _ _ form spell
    exact ⟨Build.property p colon value,property ⟨spell,valid _ _⟩ ok.1⟩

/-- Simultaneously preserve every element and every source-order member.
A nested value is read by the fold, while a root value must also be
selected correctly by ShallowestContainedJSONValue. -/
theorem correct_complete {tokens : JSONText.Tokens} (expr : JSONText.Expression tokens tree)
    (align : Correspond c tokens ts) (valid : ValidTokens choice tokens) :
    ∃ b : Build c .AssignmentExpression ts, Correct choice b tree ∧ Complete b := by
  induction expr using JSONText.Expression.rec
      (motive_2 := fun xs children _ => ∀ ts, Correspond c xs ts → ValidTokens choice xs →
        ∃ b : Build c .ElementList ts, Maps choice b (.elements children) ∧ Complete b)
      (motive_3 := fun xs fields _ => ∀ ts, Correspond c xs ts → ValidTokens choice xs →
        ∃ b : Build c .PropertyDefinitionList ts, Maps choice b (.properties fields) ∧ Complete b)
      generalizing ts with
  | literal => exact atom_complete align.one (cons_valid valid).1
  | emptyArray =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark
    rename_i left
    cases rest.one with
    | rightSquare right => exact ⟨Build.asArray (Build.emptyArray left right),asArray emptyArray,
        Complete.asArray Complete.emptyArray⟩
  | emptyObject =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark
    rename_i left
    cases rest.one with
    | rightBrace right => exact ⟨Build.asObject (Build.emptyObject left right),asObject emptyObject,
        Complete.asObject Complete.emptyObject⟩
  | array _ ih =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark
    rename_i left
    obtain ⟨_,_,rfl,inner,close⟩ := rest.split
    obtain ⟨items,ok,done⟩ := ih _ inner (append_valid (cons_valid valid).2).1
    cases close.one with
    | rightSquare right => exact ⟨Build.asArray (Build.array left right items),asArray (array ok),
        Complete.asArray (Complete.array done)⟩
  | object _ ih =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark
    rename_i left
    obtain ⟨_,_,rfl,inner,close⟩ := rest.split
    obtain ⟨items,ok,done⟩ := ih _ inner (append_valid (cons_valid valid).2).1
    cases close.one with
    | rightBrace right => exact ⟨Build.asObject (Build.object left right items),asObject (object ok),
        Complete.asObject (Complete.object done)⟩
  | first _ ih =>
    rename_i ts h valid
    obtain ⟨value,ok,done⟩ := ih h valid
    exact ⟨Build.first value,first ok.1,Complete.first done⟩
  | more _ _ prior last =>
    rename_i ts h valid
    obtain ⟨_,_,rfl,before,rest⟩ := h.split
    obtain ⟨_,_,rfl,mark,after⟩ := rest.head
    cases mark
    rename_i comma
    obtain ⟨lhs,rhs⟩ := append_valid valid
    obtain ⟨items,prev,prevDone⟩ := prior _ before lhs
    obtain ⟨value,ok,done⟩ := last after (cons_valid rhs).2
    exact ⟨Build.more items comma value,more prev ok.1,Complete.more prevDone done⟩
  | firstMember _ ih =>
    rename_i ts h valid
    obtain ⟨_,_,rfl,key,rest⟩ := h.head
    obtain ⟨_,_,rfl,mark,after⟩ := rest.head
    cases mark
    rename_i colon
    obtain ⟨form,rhs⟩ := cons_valid valid
    obtain ⟨value,ok,done⟩ := ih after (cons_valid rhs).2
    obtain ⟨b,pair,pairDone⟩ := entry_complete key form colon ok done
    exact ⟨Build.firstMember b,pass (fun _ => rfl) pair,Complete.firstMember pairDone⟩
  | nextMember _ _ prior last =>
    rename_i ts h valid
    obtain ⟨_,_,rfl,before,rest⟩ := h.split
    obtain ⟨_,_,rfl,mark,next⟩ := rest.head
    cases mark
    rename_i comma
    obtain ⟨_,_,rfl,key,more⟩ := next.head
    obtain ⟨_,_,rfl,mark,after⟩ := more.head
    cases mark
    rename_i colon
    obtain ⟨lhs,rhs⟩ := append_valid valid
    obtain ⟨form,tail⟩ := cons_valid (cons_valid rhs).2
    obtain ⟨items,prev,prevDone⟩ := prior _ before lhs
    obtain ⟨value,ok,done⟩ := last after (cons_valid tail).2
    obtain ⟨b,pair,pairDone⟩ := entry_complete key form colon ok done
    exact ⟨Build.nextMember items comma b,nextMember prev pair,
      Complete.nextMember prevDone pairDone⟩

theorem correct {tokens : JSONText.Tokens} (expr : JSONText.Expression tokens tree)
    (align : Correspond c tokens ts) (valid : ValidTokens choice tokens) :
    ∃ b : Build c .AssignmentExpression ts, Correct choice b tree := by
  obtain ⟨b,h,_⟩ := correct_complete expr align valid
  exact ⟨b,h⟩

end Projection

/-- For every successful document, exhibit an actual wrapped Script
whose ECMAScript projection is the very same tree, down to the original
spelling and value of each primitive. -/
theorem project_document (doc : Parser.document choice s = some tree) :
    ∃ w : Script.Witness s, Script.project choice (root w.derivation) = some tree := by
  obtain ⟨ts,scan,expr⟩ := (JSONText.document_tree _ _ _).mp doc
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,full⟩ := tokenize_wrapped (s := s) scan
  obtain ⟨_,correct⟩ := Projection.correct expr align (Projection.valid_scan scan)
  obtain ⟨p,proof⟩ := Projection.wrap left right last correct.2
  exact ⟨⟨{},rfl,gs,_,full,p⟩,proof⟩

theorem checked_document (r : Runtime.Realm) (s : JSString)
    (doc : Parser.document r.options.roundUp s = some tree) :
    ∃ w : Script.Witness s, Script.checked r s w = parseJSON r s := by
  obtain ⟨w,proof⟩ := project_document doc
  exact ⟨w,Script.agree r s w tree proof doc⟩

theorem checked_text (r : Runtime.Realm) (s : JSString)
    (text : JSONText.Text (UTF16.stringToCodePoints s)) :
    ∃ w : Script.Witness s, Script.checked r s w = parseJSON r s := by
  obtain ⟨_,doc⟩ := (JSONText.exact r.options.roundUp s).mpr text
  exact checked_document r s doc

end Ecma262.Grammar.JSONScript
