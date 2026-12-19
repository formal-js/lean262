module

public import Ecma262.Runtime.SyntaxCoverage
public import Ecma262.Runtime.OptionalAudit.Steps
public import Ecma262.Grammar.Notation.Lookahead

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OptionalAudit
open Grammar ScriptSyntax SyntaxCoverage

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg : Config} {tail : Bool}
  {ts : Stream} {ρ : Env} {path : List Nat} {base chainNode : Node}
  {x : Syntax.Expr} {first : IR.Step} {rest : List IR.Step} {priv : Bool}

def translates (r : Realm) (opts : Options) (path : List Nat) (cfg : Config)
    (tail : Bool) (n : Node) (piece : Piece) : Prop :=
  n.fold (compileNode r opts) path cfg tail = .ok piece

private def collect (r : Realm) (opts : Options) (path : List Nat) (cfg : Config)
    (tail : Bool) (nt : NT) (ns : List Node) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) ns).zipIdx.mapM fun (n,i) =>
    n (i::path) cfg (Tail.child nt ns i && tail) >>= fun part => pure part

theorem apply_chain
    (left : translates r opts (0 :: path) cfg false base (.expr x))
    (right : translates r opts (1 :: path) cfg tail chainNode (.part (.chain first rest priv))) :
    translates r opts path cfg tail (.production .OptionalExpression ts ρ [base,chainNode])
      (.expr {code := .optionalChain x.code first rest, privateRef := priv}) := by
  unfold translates at *
  have collected : collect r opts path cfg tail .OptionalExpression [base,chainNode] =
      .ok [.expr x,.part (.chain first rest priv)] := by
    simp only [collect,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
      show Tail.child .OptionalExpression [base,chainNode] 0 = false from rfl,
      show Tail.child .OptionalExpression [base,chainNode] 1 = true from rfl,
      Bool.false_and,Bool.and_false,Bool.true_and,left,right]
    rfl
  conv => lhs; whnf; pattern List.mapM _ _; tactic => exact collected
  rfl

theorem no_tail_children (ns : List Node) (i : Nat) : Tail.child .OptionalChain ns i = false := by
  simp [Tail.child]
  split <;> rfl

theorem template (lead : Node) (span : Stream) (env : Env) (body : List Node) :
    (Node.production .OptionalChain ts ρ
      [lead,.production .TemplateLiteral span env body]).fold (compileNode r opts) path cfg tail =
        .error .syntaxError := rfl

private theorem translation {ns : List Node} {p : Piece} {ps : List Piece}
    (valid : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
       (.production .OptionalChain ts ρ ns) = true)
    (collected : collect r opts path cfg tail .OptionalChain ns = .ok (p :: ps))
    (head : (∀ x, p ≠ .expr x)) :
    (Node.production .OptionalChain ts ρ ns).fold (compileNode r opts) path cfg tail =
      dispatch r cfg opts tail .OptionalChain (p :: ps) := by
  conv => lhs; rw [Node.fold]; unfold compileNode; rw [valid]
  conv => lhs; whnf; pattern List.mapM _ _; tactic => exact collected
  cases p <;> first | rfl | exact (head _ rfl).elim

structure Code where
  first : IR.Step
  rest : List IR.Step
  privateRef : Bool

def Code.piece (c : Code) : Piece := .part (.chain c.first c.rest c.privateRef)

def emit (prev : Option Code) (suffix : IR.Step) : Code :=
  let p := match suffix with | .privateName _ => true | _ => false
  match prev with
  | none => ⟨suffix,[],p⟩
  | some c => ⟨c.first,c.rest ++ [suffix],p⟩

def leadPiece : Option Code → Piece
  | none => .word [63,46]
  | some c => c.piece

def publicStep (units : Units) (strict : Bool) : IR.Step :=
  if h : units.length < 2^53 then .named ⟨units,h⟩ strict else .unavailableName strict

theorem terminal {span : Stream} (spell : spelling span = w) :
    translates r opts path cfg tail (.terminal span) (.word w) := by
  subst w; rfl

theorem public_name (spell : identifierCodePoints (.token .IdentifierName tok kids) = some ps) :
    translates r opts path cfg tail (.token .IdentifierName tok kids)
      (.part (Syntax.publicName (ps.flatMap UTF16.encode))) := by
  unfold translates
  change (do
    let p ← Syntax.token r cfg .IdentifierName (.token .IdentifierName tok kids)
    pure (ofPart p)) = _
  unfold Syntax.token
  rw [spell]
  change Except.ok (ofPart (Syntax.publicName (ps.flatMap UTF16.encode))) = _
  unfold Syntax.publicName
  split <;> rfl

theorem private_name (spell : identifierStringValue (.token .PrivateIdentifier tok kids) = some name) :
    translates r opts path cfg tail (.token .PrivateIdentifier tok kids)
      (.part (.name name true)) := by
  unfold translates
  change (do
    let p ← Syntax.token r cfg .PrivateIdentifier (.token .PrivateIdentifier tok kids)
    pure (ofPart p)) = _
  unfold Syntax.token
  obtain ⟨_,codes,units⟩ := Option.bind_eq_some_iff.mp spell
  simp only [codes,units]
  rfl

/-- The leading punctuation (or prior chain) is compiled separately.
An Arguments or Expression child stands for its actual translation at
the selected path, not for a pre-evaluated value. -/
inductive Suffix (r : Realm) (opts : Options) (path : List Nat) (cfg : Config) (tail : Bool) :
    Option Code → List Node → List Piece → IR.Step → Prop where
  | call (arguments : translates r opts (1 :: path) cfg false
      (.production .Arguments span env nodes) (.part (.arguments items))) :
      Suffix r opts path cfg tail prev [.production .Arguments span env nodes]
        [.part (.arguments items)] (.call items tail)
  | computed (l : spelling left = [91]) (u : spelling right = [93])
      (index : translates r opts (2 :: path) cfg false
        (.production .Expression span env nodes) (.expr kexpr)) :
      Suffix r opts path cfg tail prev
        [.terminal left,.production .Expression span env nodes,.terminal right]
        [.word [91],.expr kexpr,.word [93]] (.computed kexpr.code cfg.strict)
  | named (name : identifierCodePoints (.token .IdentifierName t kids) = some ps) :
      Suffix r opts path cfg tail none [.token .IdentifierName t kids]
        [.part (Syntax.publicName (ps.flatMap UTF16.encode))]
        (publicStep (ps.flatMap UTF16.encode) cfg.strict)
  | dotNamed (dot : spelling span = [46])
      (name : identifierCodePoints (.token .IdentifierName t kids) = some ps) :
      Suffix r opts path cfg tail (some c) [.terminal span,.token .IdentifierName t kids]
        [.word [46],.part (Syntax.publicName (ps.flatMap UTF16.encode))]
        (publicStep (ps.flatMap UTF16.encode) cfg.strict)
  | privateName (name : identifierStringValue (.token .PrivateIdentifier t kids) = some s) :
      Suffix r opts path cfg tail none [.token .PrivateIdentifier t kids]
        [.part (.name s true)] (.privateName s)
  | dotPrivate (dot : spelling span = [46])
      (name : identifierStringValue (.token .PrivateIdentifier t kids) = some s) :
      Suffix r opts path cfg tail (some c) [.terminal span,.token .PrivateIdentifier t kids]
        [.word [46],.part (.name s true)] (.privateName s)

variable {prev : Option Code} {ns : List Node} {ps : List Piece} {suffix : IR.Step}
    {lead : Node}

theorem Suffix.dispatch (e : Suffix r opts path cfg tail prev ns ps suffix) :
    SyntaxCoverage.dispatch r cfg opts tail .OptionalChain (leadPiece prev :: ps) =
      .ok (emit prev suffix).piece := by
  cases e with
  | call | computed => cases prev <;> rfl
  | named | dotNamed =>
    unfold Syntax.publicName publicStep
    split <;> rfl
  | _ => rfl

private theorem Suffix.collect (e : Suffix r opts path cfg tail prev ns ps suffix)
    (h : translates r opts (0 :: path) cfg false lead (leadPiece prev)) :
    collect r opts path cfg tail .OptionalChain (lead :: ns) = .ok (leadPiece prev :: ps) := by
  cases e
  case' computed left right index =>
    have l := terminal (r := r) (opts := opts) (path := 1 :: path) (cfg := cfg) (tail := false) left
    have u := terminal (r := r) (opts := opts) (path := 3 :: path) (cfg := cfg) (tail := false) right
  case' named name =>
    have t := public_name (r := r) (opts := opts) (path := 1 :: path) (cfg := cfg) (tail := false) name
  case' dotNamed dot name =>
    have l := terminal (r := r) (opts := opts) (path := 1 :: path) (cfg := cfg) (tail := false) dot
    have t := public_name (r := r) (opts := opts) (path := 2 :: path) (cfg := cfg) (tail := false) name
  case' privateName name =>
    have t := private_name (r := r) (opts := opts) (path := 1 :: path) (cfg := cfg) (tail := false) name
  case' dotPrivate dot name =>
    have l := terminal (r := r) (opts := opts) (path := 1 :: path) (cfg := cfg) (tail := false) dot
    have t := private_name (r := r) (opts := opts) (path := 2 :: path) (cfg := cfg) (tail := false) name
  all_goals
    unfold translates at *
    simp only [collect,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,no_tail_children,Bool.false_and,Bool.and_false,Nat.reduceAdd, *]
    rfl

theorem Suffix.translates (e : Suffix r opts path cfg tail prev ns ps suffix)
    (h : translates r opts (0 :: path) cfg false lead (leadPiece prev)) :
    translates r opts path cfg tail (.production .OptionalChain ts ρ (lead :: ns))
      (emit prev suffix).piece := by
  unfold OptionalAudit.translates
  refine Eq.trans (translation ?_ (e.collect h) ?_) e.dispatch
  · cases e <;> rfl
  · cases prev <;> intro x h <;> cases h

/-- The left-recursive grammar. Only the outermost suffix can inherit a
tail position. The arguments and computed expressions are arbitrary. -/
inductive Generated (r : Realm) (opts : Options) (cfg : Config) :
    List Nat → Bool → Node → Code → Prop where
  | first (spell : spelling w = [63,46])
      (s : Suffix r opts location cfg position none nodes pieces action) :
      Generated r opts cfg location position (.production .OptionalChain span env (.terminal w :: nodes))
        (emit none action)
  | more (previous : Generated r opts cfg (0 :: location) false n c)
      (s : Suffix r opts location cfg position (some c) nodes pieces action) :
      Generated r opts cfg location position (.production .OptionalChain span env (n :: nodes))
        (emit (some c) action)

theorem Generated.translated {c : Code} (gen : Generated r opts cfg path tail chainNode c) :
    translates r opts path cfg tail chainNode c.piece := by
  induction gen with
  | first spell s => exact s.translates (terminal spell)
  | more _ s ih => exact s.translates ih

/-- A single compositional statement from the actual tree translation
through the small-step evaluator, also valid for nested OptionalExpression. -/
theorem correspondence {c : Code}
    (left : translates r opts (0 :: path) cfg false base (.expr x))
    (gen : Generated r opts cfg (1 :: path) tail chainNode c) (δ : Dispatch) :
    ∃ y : Syntax.Expr,
      translates r opts path cfg tail (.production .OptionalExpression ts ρ [base,chainNode])
        (.expr y) ∧ y.target = .invalid ∧ y.privateRef = c.privateRef ∧
        ReferenceRecords.run δ (y.eval r) =
          ReferenceRecords.followed (ReferenceRecords.run δ (x.eval r)) fun ref =>
            ReferenceRecords.followed (ReferenceRecords.valueOf δ r ref) fun value =>
              guarded δ r (c.first.denote r) (IR.Step.denoteAll r c.rest) value ref := by
  exact ⟨_,apply_chain left gen.translated,rfl,rfl,evaluation ..⟩

/-- The `?.` token is unavailable before an ASCII decimal digit,
including in Annex B mode. A leading non-ASCII digit does not disallow it. -/
theorem punctuator (next : CodePoint) (more : Source) :
    lexical cfg .OptionalChainingPunctuator ([63,46] ++ (next :: more)) (next :: more) ↔
      (next.val < 48 ∨ 57 < next.val) := by
  rw [Notation.optional_chaining,← (Notation.named_lookaheads _ _).1]
  simp [ahead,input,DecimalDigit]
  omega

theorem punctuator_end : lexical cfg .OptionalChainingPunctuator [63,46] [] :=
  (Notation.optional_chaining cfg []).mpr (fun h => by
    have := (Notation.named_lookaheads cfg []).1.mpr h
    contradiction)

end Ecma262.Runtime.OptionalAudit
