module

public import Ecma262.Runtime.LiteralObjects.Identifiers
public import Ecma262.Grammar.JSONScript.Projection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralObjects.IdentifierParse
open Grammar JSONScript

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

/-- Build an arbitrary nonempty sequence of dollar signs using the
actual left-recursive IdentifierName production. -/
private def start (c : Config) : Build c .IdentifierName (input [36]) :=
  .chain (.head _) (.chain (.head _) ⟨_,.tail _ (.head _),fun _ _ => .chars rfl .done⟩)

private def part (c : Config) : Build c .IdentifierPart (input [36]) :=
  .chain (.head _) ⟨_,.tail _ (.head _),fun _ _ => .chars rfl .done⟩

private theorem append_input (s : Source) (tail : Grammar.Stream) :
    input s ++ (input [36] ++ tail) = input (s ++ [36]) ++ tail := by
  simp only [input,List.map_append,List.append_assoc]

private def next {c : Config} {s : Source} (b : Build c .IdentifierName (input s)) :
    Build c .IdentifierName (input (s ++ [36])) :=
  ⟨_,.tail _ (.head _),fun env tail => (append_input s tail) ▸
    (b.call (ρ := env) (args := []) ((part c).call (tail := tail) (args := []) .done))⟩

private theorem cast_forest {c : Config} {env body ts ts' rest}
    (d : Derivation c (productions c) env body ts rest) (eq : ts = ts') :
    (eq ▸ d : Derivation c (productions c) env body ts' rest).forest = d.forest := by
  cases eq
  rfl

private theorem next_value {c : Config} {s : Source} (b : Build c .IdentifierName (input s))
    (ok : ∀ env tail, identifierCodePoints (b.node env tail) = some s) (env : Env) (tail : Grammar.Stream) :
    identifierCodePoints ((next b).node env tail) = some (s ++ [36]) := by
  unfold Build.node next
  simp only [cast_forest,Build.call_forest,Derivation.forest]
  change (do return (← [identifierCodePoints (b.node (bindArgs c env []) (input [36] ++ tail)),
    some ([36] : Source)].mapM id).flatten : Option Source) = _
  rw [ok]
  simp

private theorem next_ready {c : Config} {s : Source} (b : Build c .IdentifierName (input s))
    (ok : ∀ env tail, fullyRefined (b.node env tail) = true) (env : Env) (tail : Grammar.Stream) :
    fullyRefined ((next b).node env tail) = true := by
  unfold Build.node next
  simp only [cast_forest,Build.call_forest,Derivation.forest]
  change (true && (fullyRefined (b.node (bindArgs c env []) (input [36] ++ tail)) && true)) = true
  rw [ok]
  rfl

theorem family (c : Config) (n : Nat) :
    ∃ (s : Source) (b : Build c .IdentifierName (input s)),
      (s.flatMap UTF16.encode).length = n+1 ∧
      (∀ env tail, identifierCodePoints (b.node env tail) = some s) ∧
      (∀ env tail, fullyRefined (b.node env tail) = true) := by
  induction n with
  | zero => exact ⟨[36],start c,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨s,b,size,ok,ready⟩ := ih
    refine ⟨s ++ [36],next b,?_,next_value b ok,next_ready b ready⟩
    rw [List.flatMap_append,List.length_append,size]
    rfl

theorem lexical (c : Config) (n : Nat) :
    ∃ (t : Token) (p : Parse c .IdentifierName [] (input t.text)),
      (t.text.flatMap UTF16.encode).length = n+1 ∧
      identifierCodePoints (.token .IdentifierName t [root p]) = some t.text ∧
      fullyRefined (root p) = true := by
  obtain ⟨s,b,size,ok,ready⟩ := family c n
  refine ⟨⟨s,false,[]⟩,b.parse [],size,?_,by rw [Build.root_parse]; apply ready⟩
  rw [Build.root_parse]
  change (do return (← [identifierCodePoints (b.node (bindArgs c (fun _ => false) []) [])].mapM id).flatten :
    Option Source) = some s
  rw [ok]
  simp

def nullToken : Token := ⟨[110,117,108,108],false,[]⟩
def optionalToken : Token := ⟨[63,46],false,[]⟩

def optionalParse {c : Config} {t : Token} (p : Parse c .IdentifierName [] (input t.text)) :
    Parse c .OptionalExpression [] [nullToken,optionalToken,t] := by
  refine Derivation.call (part := [nullToken,optionalToken,t]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [nullToken]) (ts := [optionalToken,t]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := [nullToken]) (ts := [optionalToken,t]) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    refine Derivation.call (part := [nullToken]) (ts := [optionalToken,t]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.token ?_ .done) rfl .done
    exact .call (part := input nullToken.text) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars rfl .done) rfl .done
  · refine Derivation.call (part := [optionalToken,t]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    exact .word rfl (.token (Build.lexical p _) .done)

private def yieldEnv (env : Env) : Env := bindArgs {} env [.pass .Yield,.pass .Await]

private def optionalShape (t : Token) (trees : List Node) : Node :=
  let env : Env := fun _ => false
  .production .OptionalExpression [nullToken,optionalToken,t] env [
    .production .MemberExpression [nullToken] (yieldEnv env) [
      .production .PrimaryExpression [nullToken] (yieldEnv (yieldEnv env)) [
        .production .Literal [nullToken] env [
          .token .NullLiteral nullToken [
            .production .NullLiteral (input nullToken.text) env [.terminal (input nullToken.text)]]]]],
    .production .OptionalChain [optionalToken,t] (yieldEnv env) [
      .terminal [optionalToken],.token .IdentifierName t trees]]

def optionalTree (t : Token) (tree : Node) : Node := optionalShape t [tree]

theorem optional_root {c : Config} {t : Token} (p : Parse c .IdentifierName [] (input t.text)) :
    root (optionalParse p) = optionalTree t (root p) := by
  change optionalShape t (Build.lexical p (yieldEnv (fun _ => false))).forest = _
  rw [Build.lexical_forest]
  rfl

theorem optional_ready (t : Token) {tree : Node} (ok : fullyRefined tree = true) :
    runtimeCoversReady (optionalTree t tree) = true := by
  rw [runtimeCoversReady_eq]
  change (true && (true && ((true && (true && ((true && (fullyRefined tree && true)) && true))) &&
    true))) = true
  rw [ok]
  rfl

private def useToken (r : Realm) (c : Config) (legacy : Bool)
    (answer : Syntax.Translation (Syntax.Part)) : Syntax.Translation (Syntax.Part) :=
  let chain : Syntax.Translation (Syntax.Part) := do
    Syntax.production r c legacy .OptionalChain (← [.ok (.word [63,46]),answer].mapM id)
  do
    Syntax.production r c legacy .OptionalExpression (← [.ok (Syntax.result (.literal .null)),chain].mapM id)

/-- `null?.` followed by a name beyond the String bound. -/
def optionalCode (strict : Bool) : IR.Code :=
  .optionalChain (.literal .null) (.unavailableName strict) []

/-- The chain short-circuits on the null base, before SV is required. -/
theorem optional_eval (r : Realm) (strict : Bool) :
    (optionalCode strict : IR.Code).denote r = (do return .value (← (.done .undefined : Program Value))) :=
  rfl

theorem optional_translation (r : Realm) (c : Config) (legacy : Bool) (t : Token)
    {tree : Node} (ok : fullyRefined tree = true) (large : 2^53 ≤ (t.text.flatMap UTF16.encode).length)
    (name : identifierCodePoints (.token .IdentifierName t [tree]) = some t.text) :
    Syntax.translate r c legacy (optionalTree t tree) =
      .ok (.expression {code := optionalCode c.strict}) := by
  have stage : Syntax.translate r c legacy (optionalTree t tree) =
      useToken r c legacy (Syntax.token r c .IdentifierName (.token .IdentifierName t [tree])) := by
    unfold Syntax.translate
    rw [optional_ready t ok]
    cases c with
    | mk _ _ strict _ _ _ => cases strict <;> rfl
  rw [stage,Names.identifier_oversized r c name large]
  rfl

end Ecma262.Runtime.LiteralObjects.IdentifierParse
