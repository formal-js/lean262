import Ecma262.Runtime.LiteralObjects.Access
import Ecma262.Runtime.LiteralObjects.IdentifierParse
import Ecma262.Runtime.LiteralObjects.Duplicates
import Ecma262.Runtime.LiteralObjects.ClassNames
import Ecma262.Grammar.JSONScript.String

namespace Checks.LiteralNames
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.LiteralObjects
open Ecma262.Runtime.LiteralObjects.Names

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def parsedName (t : Token) (p : Parse {} .StringLiteral [] (input t.text)) :
    Parse {} .LiteralPropertyName [] [t] :=
  .call (part := [t]) (ts := []) (r := ⟨[],[.token .StringLiteral []],.always⟩)
    (.tail _ (.head _)) (by simp) (.token p .done) rfl .done

theorem parsed_root (t : Token) (p : Parse {} .StringLiteral [] (input t.text)) :
    root (parsedName t p) =
      .production .LiteralPropertyName [t] (fun _ => false) [quoted t (root p)] := by
  have forest {ts : Grammar.Stream} (q : Parse {} .StringLiteral [] ts) :
      q.forest = [root q] := by
    cases q with
    | call _ _ _ _ next =>
      cases next
      simp only [root,Derivation.forest,List.append_nil]
  change Node.production .LiteralPropertyName [t] (fun _ => false) [.token .StringLiteral t p.forest] = _
  rw [forest]
  rfl

theorem translated (r : Realm) (t : Token) {ts : Grammar.Stream} (p : Parse {} .StringLiteral [] ts)
    (h : stringUnits (root p) = some u) :
    tokenName r {} (quoted t (root p)) = .ok (decodedName u) := by
  cases p with
  | call _ _ _ _ next =>
    cases next
    simp only [root] at *
    exact decoded r {} t h (by simp [validString]) (by simp [validNumeric])

/-- These are actual derivations of the ECMAScript literal property
production. No bound is placed on the source or decoded units. -/
theorem literal_property (r : Realm) {tail u : Units} (body : JSONText.Body tail u) :
    let t : Token := ⟨JSONScript.Quoted.points (34 :: tail),false,[]⟩
    ∃ p : Parse {} .StringLiteral [] (input t.text),
      tokenName r {} (quoted t (root p)) = .ok (decodedName u) ∧
      propName r (root (parsedName t p)) =
        (match fromUnits u with
         | some s => Program.done (some s)
         | none => required none) ∧
      ∀ span env rhs, ExpressionErrors.protoDefinition (colon (quoted t (root p)) span env rhs) =
        .ok (u == (lit "__proto__").val) := by
  intro t
  obtain ⟨p,d,_⟩ := JSONScript.Quoted.parse body {}
  change stringUnits (root p) = some u at d
  refine ⟨p,translated r t p d,?_,fun span env rhs => static_key t span env rhs d⟩
  rw [parsed_root,prop_name r t _ d]
  cases fromUnits u <;> rfl

theorem oversized (r : Realm) (n : Nat) (large : 2^53 ≤ n) :
    ∃ (t : Token) (p : Parse {} .StringLiteral [] (input t.text)),
      tokenName r {} (quoted t (root p)) = .ok .unavailable ∧
      propName r (root (parsedName t p)) = required none ∧
      ∀ span env rhs, ExpressionErrors.protoDefinition (colon (quoted t (root p)) span env rhs) =
        .ok false := by
  let units : Units := List.replicate n 95
  have body : JSONText.Body (units ++ [34]) units := by
    unfold units
    clear large
    induction n with
    | zero => exact .close
    | succ _ ih =>
      rw [List.replicate_succ,List.cons_append]
      exact .plain (by decide) ih
  have length : 2^53 ≤ units.length := by simpa [units]
  have neq : units ≠ (lit "__proto__").val := by
    intro eq
    rw [eq] at length
    exact Nat.not_lt.mpr length (lit "__proto__").property
  obtain ⟨p,ok,stat,key⟩ := literal_property r body
  rw [too_large length] at ok
  simp only [fromUnits,Nat.not_lt.mpr length,↓reduceDIte] at stat
  exact ⟨_,p,ok,stat,fun span env rhs => by rw [key,beq_eq_false_iff_ne.mpr neq]⟩

theorem duplicate_kept (expr : IR.Code) (u : Units) (large : 2^53 ≤ u.length) :
    let pair := IR.Property.pair (.text (lit "__proto__")) expr
    let items := [pair,.pair (decodedName u) expr,pair]
    duplicateProto items false = true ∧ duplicateProto items true = false := by
  rw [too_large large]
  exact ⟨rfl,rfl⟩

theorem strict_error (r : Realm) (c : Config) (t : Token) (tree : Node)
    (bad : validString c.strict tree = false) :
    tokenName r c (quoted t tree) = .error .syntaxError := by
  unfold tokenName Syntax.token
  simp only [token_valid,bad,Bool.and_false]
  rfl

theorem template_check (strict moduleGoal json : Bool) (span : Grammar.Stream)
    (env : Env) (children : List Node) :
    let node := Node.production .TemplateLiteral span env children
    ExpressionErrors.checkPrimary strict moduleGoal json node =
      if validTemplate node then .ok () else .error .syntaxError := by
  intro node
  unfold node
  simp only [ExpressionErrors.checkPrimary]
  split <;> rfl

private def field (t : Token) (tree : Node) : Node :=
  let env : Env := fun _ => false
  .production .ClassElement [t,ASI.semi] env [
    .production .FieldDefinition [t] env [.production .ClassElementName [t] env [
      .production .PropertyName [t] env [.production .LiteralPropertyName [t] env [quoted t tree]]]],
    .terminal [ASI.semi]]

theorem field_keys (t : Token) {tree : Node} {u : Units} (h : stringUnits tree = some u) :
    prototypeKeys (field t tree) = [Classes.PropertyName.decoded u] := by
  have key : Classes.propertyName (field t tree) = some (.decoded u) := by
    change (do return Classes.PropertyName.decoded (← stringUnits (quoted t tree))) = _
    rw [token_units t h]
    rfl
  change [field t tree].filterMap Classes.propertyName = _
  simp [key]

theorem field_oversized (t : Token) {tree : Node} {u : Units}
    (h : stringUnits tree = some u) (large : 2^53 ≤ u.length)
    (choice : NumericText.Choice) (names : List JSString) :
    ¬ PrototypePropertyNameList choice (field t tree) names :=
  Classes.prototype_oversized large (by rw [field_keys t h]; exact .head _) choice names

namespace Identifiers
open Ecma262.Runtime.LiteralObjects.IdentifierParse

/-- The same spelling is a literal property whose evaluation would
need an unavailable String, and an optional-chain name whose evaluation
is skipped altogether. Both parse trees use the actual token. -/
theorem skipped (r : Realm) (c : Config) (legacy : Bool) (n : Nat) (large : 2^53 ≤ n+1) :
    ∃ (t : Token) (p : Parse c .IdentifierName [] (input t.text))
      (d : Parse c .LiteralPropertyName [] [t]),
      (t.text.flatMap UTF16.encode).length = n+1 ∧
      (do
        let name ← Syntax.token r c .IdentifierName (.token .IdentifierName t [root p])
        literalPropertyName [name]) = .ok .unavailable ∧
      propName r (root d) = required none ∧
      Syntax.translate r c legacy (root (optionalParse p)) =
        .ok (.expression {code := IdentifierParse.optionalCode c.strict}) := by
  obtain ⟨t,p,size,decoded,ready⟩ := IdentifierParse.lexical c n
  let b : JSONScript.Build c .LiteralPropertyName [t] := .token t (.head _) p
  have bound : 2^53 ≤ (t.text.flatMap UTF16.encode).length := size.symm ▸ large
  refine ⟨t,p,b.parse [],size,?_,?_,?_⟩
  · rw [identifier_oversized r c decoded bound]
    rfl
  · rw [JSONScript.Build.root_parse]
    simp only [b,JSONScript.Build.node,JSONScript.Build.token,Derivation.forest,
      JSONScript.Build.lexical_forest]
    rw [identifier_prop r t _ decoded,fromUnits,dite_eq_right (Nat.not_lt.mpr bound)]
  · rw [optional_root]
    exact optional_translation r c legacy t ready bound decoded

theorem getter_failure (r : Realm) (strict : Bool) (obj : ObjectId) (k : JSString)
    {δ : Dispatch} {h h' : Heap} {e : Abrupt}
    (effect : Executes δ h (.invoke obj (.get (.str k) (.object obj))) h' (.error e))
    (x : Syntax.Expr)
    (ref : x.eval r = .done (.ref ⟨.property (.object obj) (.inl (.string k)) none,strict⟩)) :
    Runs δ h ((member x strict).eval r) h' (.error e) ∧
    Runs δ h (optionalChain r (x.eval r) (.unavailableName strict) []) h' (.error e) := by
  refine ⟨(member_iff _ _ _).mpr ⟨e,?_,rfl⟩,?_⟩
  · rw [ref]; exact .step effect .done
  · rw [ref]; exact (optional_iff _ _ _ _).mpr (.inr ⟨e,.step effect .done,rfl⟩)

theorem getter_skips (r : Realm) (strict : Bool) (obj : ObjectId) (k : JSString)
    (rest : List ChainStep) {δ : Dispatch} {h h' : Heap} {v : Value}
    (nullish : v = .undefined ∨ v = .null)
    (effect : Executes δ h (.invoke obj (.get (.str k) (.object obj))) h' (.ok v)) :
    let base : Evaluation := .done (.ref ⟨.property (.object obj) (.inl (.string k)) none,strict⟩)
    Runs δ h (optionalChain r base (.unavailableName strict) rest) h' (.ok (.value .undefined)) := by
  intro base
  apply (optional_iff _ _ _ _).mpr
  exact .inl ⟨v,.ref ⟨.property (.object obj) (.inl (.string k)) none,strict⟩,
    .step effect .done,nullish,rfl⟩

theorem skipped_arm (r : Realm) (x : Syntax.Expr) (strict : Bool) (other : Evaluation) :
    conditional r (.done (.value (.boolean false))) ((member x strict).eval r) other =
      evalValue r other := rfl

theorem valid_name (r : Realm) (c : Config) (s : JSString) {n : Node}
    (ok : identifierStringValue n = some s) :
    (do
      let name ← Syntax.token r c .IdentifierName n
      literalPropertyName [name]) = .ok (.text s) := by
  rw [identifier_available r c ok]
  rfl

end Identifiers

end Checks.LiteralNames
