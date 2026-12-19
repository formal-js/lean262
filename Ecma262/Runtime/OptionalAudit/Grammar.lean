module

public import Ecma262.Runtime.OptionalAudit.Translation
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OptionalAudit
open Grammar ScriptSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Inversion at a call site. In contrast to Parse, the surrounding
token suffix may be nonempty and the argument environment is arbitrary. -/
inductive Parsed (c : Config) (nt : NT) : Node → Prop where
  | mk (member : rule ∈ productions c nt)
      (body : Derivation c (productions c) env rule.rhs src rest)
      (eqn : src = span ++ rest) :
      Parsed c nt (.production nt span env body.forest)

/-- The child obligations owned by other productions. Arguments and
index expressions admit arbitrary effects and abrupt completions.
The TemplateLiteral alternatives are excluded by a local early error. -/
def inputAt (r : Realm) (opts : Options) (cfg : Config) (location : List Nat)
    (i : Nat) (node : Node) : Prop :=
  match node with
  | .production .Arguments .. =>
    ∃ items, translates r opts (i::location) cfg false node (.part (.arguments items))
  | .production .Expression .. =>
    ∃ x, translates r opts (i::location) cfg false node (.expr x)
  | .token .IdentifierName .. => ∃ ps, identifierCodePoints node = some ps
  | .token .PrivateIdentifier .. => ∃ name, identifierStringValue node = some name
  | _ => True

inductive Inputs (r : Realm) (opts : Options) (cfg : Config) : List Nat → Node → Prop where
  | mk (valid : validLeftHandSide cfg.moduleGoal node = true)
      (here : ∀ i child, node.children[i]? = some child → inputAt r opts cfg path i child)
      (earlier : ∀ x, node.children[0]? = some x → x.symbol = some .OptionalChain →
        Inputs r opts cfg (0 :: path) x) :
      Inputs r opts cfg path node

variable {r : Realm} {opts : Options} {cfg c : Config} {path : List Nat} {tail : Bool}
    {n : Node} {args : List Argument} {ts : Stream}

theorem parsed_root (d : Parse c nt args ts) : Parsed c nt (root d) := by
  cases d with
  | call member _ sub _ next =>
    cases next
    rw [root]
    exact .mk member sub (by simp)

private theorem terminal_spell {t : Token} (spell : t.text.map Fin.val = w) :
    spelling [t] = w := by simp [spelling,spell]

theorem generated (derivation : Parsed c .OptionalChain n) (given : Inputs r opts cfg path n) :
    ∃ code, Generated r opts cfg path tail n code := by
  induction n using Supplemental.childrenInduction generalizing path tail with
  | step n ih =>
    cases derivation with
    | mk member body eqn =>
      clear eqn
      change _ ∈ rulesOptionalChain at member
      simp only [rulesOptionalChain,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with h|h|h|h|h|h|h|h|h|h
      all_goals
        subst_vars
        cases body <;> cases given
      all_goals
        first
        | rename_i spell next valid here prior
          have leading := terminal_spell spell
        | rename_i member _ sub next valid here prior
          obtain ⟨_,previous⟩ := ih _ (List.Mem.head _) (tail := false)
            (.mk member sub rfl) (prior _ rfl rfl)
      all_goals cases next
      · rename_i more
        cases more
        obtain ⟨_,a⟩ := here 1 _ rfl
        exact ⟨_,.first leading (.call a)⟩
      · rename_i l next
        cases next
        rename_i more
        cases more
        rename_i last
        cases last
        obtain ⟨_,a⟩ := here 2 _ rfl
        exact ⟨_,.first leading (.computed (terminal_spell l) (terminal_spell (by assumption)) a)⟩
      · rename_i last
        cases last
        obtain ⟨_,a⟩ := here 1 _ rfl
        exact ⟨_,.first leading (.named a)⟩
      · rename_i last
        cases last
        contradiction
      · rename_i last
        cases last
        obtain ⟨_,a⟩ := here 1 _ rfl
        exact ⟨_,.first leading (.privateName a)⟩
      · rename_i last
        cases last
        obtain ⟨_,a⟩ := here 1 _ rfl
        exact ⟨_,.more previous (.call a)⟩
      · rename_i l next
        cases next
        rename_i more
        cases more
        rename_i last
        cases last
        obtain ⟨_,a⟩ := here 2 _ rfl
        exact ⟨_,.more previous (.computed (terminal_spell l) (terminal_spell (by assumption)) a)⟩
      · rename_i dot next
        cases next
        rename_i last
        cases last
        obtain ⟨_,a⟩ := here 2 _ rfl
        exact ⟨_,.more previous (.dotNamed (terminal_spell dot) a)⟩
      · rename_i last
        cases last
        contradiction
      · rename_i dot next
        cases next
        rename_i last
        cases last
        obtain ⟨_,a⟩ := here 2 _ rfl
        exact ⟨_,.more previous (.dotPrivate (terminal_spell dot) a)⟩

/-- All three OptionalExpression alternatives select the same evaluation
rule. The earlier OptionalExpression in the third alternative constitutes
a separate nullish check. -/
theorem split_expression (d : Parsed c .OptionalExpression n) :
    ∃ span env left right,
      n = .production .OptionalExpression span env [left,right] ∧
      (Parsed c .MemberExpression left ∨ Parsed c .CallExpression left ∨
        Parsed c .OptionalExpression left) ∧ Parsed c .OptionalChain right := by
  cases d with
  | mk member body eqn =>
    clear eqn
    change _ ∈ rulesOptionalExpression at member
    simp only [rulesOptionalExpression,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h
    all_goals
      subst_vars
      cases body
      rename_i leftRule _ leftBody next
      cases next
      rename_i last
      cases last
      refine ⟨_,_,_,_,rfl,?_,?_⟩
      · first
        | exact .inl (.mk leftRule leftBody rfl)
        | exact .inr (.inl (.mk leftRule leftBody rfl))
        | exact .inr (.inr (.mk leftRule leftBody rfl))
      · exact .mk (by assumption) (by assumption) rfl

/-- The actual optional-expression grammar, including Annex B
configurations. The hypotheses refer only to the expression on the left,
the separate Argument/Expression and name children, and local early
errors. Neither the translation of a chain nor its execution is assumed. -/
theorem parse_evaluation (d : Parse c .OptionalExpression args ts)
    (base : ∀ n, (root d).children[0]? = some n →
      ∃ x, translates r opts (0 :: path) cfg false n (.expr x))
    (inputs : ∀ n, (root d).children[1]? = some n → Inputs r opts cfg (1 :: path) n)
    (δ : Dispatch) (position : Bool) :
    ∃ left right code x y,
      (root d).children = [left,right] ∧
      translates r opts (0 :: path) cfg false left (.expr x) ∧
      Generated r opts cfg (1 :: path) position right code ∧
      translates r opts path cfg position (root d) (.expr y) ∧
      y.target = .invalid ∧ y.privateRef = code.privateRef ∧
      ReferenceRecords.run δ (y.eval r) =
        ReferenceRecords.followed (ReferenceRecords.run δ (x.eval r)) fun ref =>
          ReferenceRecords.followed (ReferenceRecords.valueOf δ r ref) fun value =>
            guarded δ r (code.first.denote r) (IR.Step.denoteAll r code.rest) value ref := by
  obtain ⟨span,env,left,right,tree,_,parsed⟩ := split_expression (parsed_root d)
  rw [tree] at base inputs ⊢
  obtain ⟨_,lx⟩ := base left rfl
  obtain ⟨_,gen⟩ := generated (tail := position) parsed (inputs right rfl)
  obtain ⟨_,result⟩ := correspondence (ts := span) (ρ := env) lx gen δ
  exact ⟨_,_,_,_,_,rfl,lx,gen,result⟩

end Ecma262.Runtime.OptionalAudit
