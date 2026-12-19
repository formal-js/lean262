module

public import Ecma262.Runtime.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ComparisonAudit
open Grammar

def symbol : ComparisonOp → List Nat
  | .lt => [60] | .gt => [62] | .le => [60,61] | .ge => [62,61]
  | .instanceOf => [105,110,115,116,97,110,99,101,111,102]
  | .member => [105,110]
  | .equal => [61,61] | .notEqual => [33,61]
  | .strict => [61,61,61] | .notStrict => [33,61,61]

def category : ComparisonOp → NT
  | .equal | .notEqual | .strict | .notStrict => .EqualityExpression
  | _ => .RelationalExpression

private def shift : Atom := .call .ShiftExpression [.pass .Yield,.pass .Await]
private def inherited (nt : NT) : Atom := .call nt [.pass .In,.pass .Yield,.pass .Await]
private def left (nt : NT) (right : Atom) (op : ComparisonOp) : Rule :=
  ⟨[],[inherited nt,.word (symbol op),right],.always⟩

/-- Both forms of membership require +In. Only ordinary membership
recurses into another RelationalExpression on the left. -/
theorem relational_rules (c : Config) :
    productions c .RelationalExpression =
    [⟨[],[shift],.always⟩] ++
    [ComparisonOp.lt,.gt,.le,.ge,.instanceOf].map (left .RelationalExpression shift) ++
    [⟨[(.In,true)],[.call .RelationalExpression [.on .In,.pass .Yield,.pass .Await],
      .word (symbol .member),shift],.always⟩,
     ⟨[(.In,true)],[.token .PrivateIdentifier [],.word (symbol .member),shift],.always⟩] := rfl

theorem equality_rules (c : Config) :
    productions c .EqualityExpression =
    [⟨[],[inherited .RelationalExpression],.always⟩] ++
    [ComparisonOp.equal,.notEqual,.strict,.notStrict].map
      (left .EqualityExpression (inherited .RelationalExpression)) := rfl

variable (r : Realm) (c : Config) (legacy tail : Bool) (x y : Syntax.Expr)

theorem compiles (op : ComparisonOp) :
    Syntax.production r c legacy (category op)
      [.expression x,.word (symbol op),.expression y] tail =
      .ok (Syntax.result (.compare x.code op y.code)) := by
  cases op <;> rfl

theorem compiles_private (name : JSString) :
    Syntax.production r c legacy .RelationalExpression
      [.name name true,.word (symbol .member),.expression y] tail =
      .ok (Syntax.result (.privateIn name y.code)) := rfl

theorem private_token (node : Node) (name : JSString)
    (spelling : identifierStringValue node = some name) :
    Syntax.token r c .PrivateIdentifier node = .ok (.name name true) := by
  cases decoded : identifierCodePoints node with
  | none => simp [identifierStringValue,decoded] at spelling
  | some ps =>
    simp [identifierStringValue,decoded] at spelling
    simp only [Syntax.token,decoded,spelling]
    rfl

end Ecma262.Runtime.ComparisonAudit
