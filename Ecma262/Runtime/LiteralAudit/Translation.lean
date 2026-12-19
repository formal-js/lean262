module

public import Ecma262.Runtime.LiteralAudit.Spine

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar ScriptSyntax
open SourceTranslation (layers)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {nt : NT} {t : Token} {x n : Node} {r : Realm} {opts : Options} {cfg c : Config}
    {ts : Grammar.Stream} {ρ : Env} {k : NT} {data : Data}

private theorem script_step (kind : k ∈ layers) (blocked : Bool) (v : Syntax.Expr)
    (path : List Nat) (tail : Bool) :
    compileNode r opts (.production k ts ρ [x])
      [fun _ cfg _ => issue (cfg.strict && blocked) (.expr v)] path cfg tail =
      issue (cfg.strict && blocked) (.expr v) := by
  simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at kind
  cases cfg with
  | mk _ _ strict _ _ _ =>
    cases strict <;> cases blocked
    all_goals
      repeat' first | rfl | (rcases kind with rfl|kind) | (cases x <;> rfl)

private theorem script_base (member : nt ∈ kinds) {prog : IR.Code}
    (tok : Syntax.token r cfg nt (.token nt t [x]) =
      issue blocked (Syntax.result prog))
    (path : List Nat) (tail : Bool) :
    Node.fold (compileNode r opts) (.token nt t [x]) path cfg tail =
      issue blocked (.expr {code := prog}) := by
  simp [kinds] at member
  rcases member with rfl|rfl|rfl|rfl
  all_goals
    change (do return ofPart (← Syntax.token r cfg _ _)) = _
    rw [tok]
    cases blocked <;> rfl

theorem Spine.script (member : nt ∈ kinds) (s : Spine nt t x n) {prog : IR.Code}
    (tok : ∀ cfg, Syntax.token r cfg nt (.token nt t [x]) =
      issue (cfg.strict && legacy nt x) (Syntax.result prog)) :
    n.fold (compileNode r opts) = fun _ cfg _ =>
      issue (cfg.strict && legacy nt x) (.expr {code := prog}) := by
  induction s with
  | atom => exact funext fun path => funext fun cfg => funext fun tail =>
      script_base member (tok cfg) path tail
  | layer kind _ ih =>
    rw [Node.fold,Node.foldChildren,Node.foldChildren,ih]
    exact funext fun path => funext fun cfg => funext fun tail =>
      script_step kind _ _ path tail

def syntaxStep (r : Realm) (c : Config) (calls : Bool) (current : Node)
    (below : List (Syntax.Translation (Syntax.Part))) : Syntax.Translation (Syntax.Part) := do
  unless validExpressionNode c.strict c.moduleGoal (r.browser || calls) current do throw .syntaxError
  match current with
  | .terminal _ => return .word current.text
  | .token nt .. => Syntax.token r c nt current
  | .production .IdentifierReference .. => Syntax.identifier c current
  | .production nt .. => Syntax.production r c calls nt (← below.mapM id)

theorem Spine.syntax_fold (s : Spine nt t x n) {prog : IR.Code}
    (tok : Syntax.token r cfg nt (.token nt t [x]) =
      issue blocked (Syntax.result prog)) (calls : Bool) :
    n.fold (syntaxStep r cfg calls) = issue blocked (Syntax.result prog) := by
  induction s with
  | atom => exact tok
  | @layer k child _ _ kind _ ih =>
    rw [Node.fold,Node.foldChildren,Node.foldChildren,ih]
    simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at kind
    cases blocked <;> repeat' first | rfl | rcases kind with rfl|kind
    all_goals cases child <;> rfl

/-- All ingredients are obtained independently of the Realm or its
implementation-defined decimal rounding policy. -/
structure Description (c : Config) (n : Node) where
  nt : NT
  member : nt ∈ kinds
  t : Token
  parse : Parse c nt [] (input t.text)
  spine : Spine nt t (root parse) n
  data : Data
  meaning : Meaning c nt (t.text.map Fin.val) data
  translates : ∀ r cfg, Syntax.token r cfg nt (.token nt t [root parse]) =
    issue (cfg.strict && legacy nt (root parse)) (Syntax.result (data.code r.options.roundUp))

theorem describe (member : nt ∈ kinds) (t : Token) (p : Parse c nt [] (input t.text))
    (s : Spine nt t (root p) n) :
    ∃ desc : Description c n, desc.nt = nt ∧ desc.t = t ∧ root desc.parse = root p := by
  obtain ⟨data,meaning,tok⟩ := token member t p
  exact ⟨⟨nt,member,t,p,s,data,meaning,tok⟩,rfl,rfl,rfl⟩

theorem describe_literal (p : Parse c .Literal args ts) : Nonempty (Description c (root p)) := by
  obtain ⟨_,member,t,sub,spine⟩ := (literal_parse p).spine
  obtain ⟨d,_⟩ := describe member t sub spine
  exact ⟨d⟩

theorem describe_primary (p : Parse c .PrimaryExpression args ts) (form : primaryLiteral (root p)) :
    Nonempty (Description c (root p)) := by
  obtain ⟨_,member,t,sub,spine⟩ := primary_spine p form
  obtain ⟨d,_⟩ := describe member t sub spine
  exact ⟨d⟩

namespace Description

def forbidden (d : Description c n) (strict : Bool) := strict && legacy d.nt (root d.parse)
def program (d : Description c n) (r : Realm) := d.data.program r.options.roundUp
def code (d : Description c n) (r : Realm) : IR.Code := d.data.code r.options.roundUp
def eval (d : Description c n) (r : Realm) : Evaluation := do return .value (← d.program r)

/-- The lowered literal evaluates to the value of its description. -/
theorem code_eval (d : Description c n) (r : Realm) :
    (d.code r).denote r = d.eval r :=
  Data.code_eval r _ (d.meaning.coherent _)

theorem ready (d : Description c n) : runtimeCoversReady n = true := by
  obtain ⟨stable,ok⟩ := d.spine.ready d.member (complete d.member d.parse)
  rw [runtimeCoversReady_eq,stable,ok]

theorem standalone (d : Description c n) (r : Realm) (cfg : Config) (calls : Bool) :
    Syntax.translate r cfg calls n =
      issue (d.forbidden cfg.strict) (Syntax.result (d.code r)) := by
  rw [Syntax.translate,d.ready]
  exact d.spine.syntax_fold (d.translates r cfg) calls

theorem body (d : Description c n) (r : Realm) (cfg : Config) (opts : Options) (path : List Nat) :
    translateBody r cfg opts n path =
      issue (d.forbidden cfg.strict) (.expr {code := d.code r}) := by
  simp only [translateBody,d.ready,Bool.not_true,Bool.false_eq_true,ite_false,
    d.spine.script d.member (d.translates r)]
  rfl

theorem expression (p : Parse c .Expression args ts) (d : Description c (root p))
    (r : Realm) (calls : Bool) :
    Syntax.expression r calls p = issue (d.forbidden (c.strict || c.moduleGoal)) (d.eval r) := by
  simp only [Syntax.expression,Syntax.expressionData,d.standalone]
  cases d.forbidden (c.strict || c.moduleGoal)
  · exact congrArg Except.ok (d.code_eval r)
  · rfl

end Description
end Ecma262.Runtime.LiteralAudit
