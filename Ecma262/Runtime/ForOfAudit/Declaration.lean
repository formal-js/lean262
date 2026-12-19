module

public import Ecma262.Runtime.ForOfAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces)
open StatementErrors (validLexicalNames)

variable {r : Realm} {cfg : Config} {opts : Options} {path : List Nat} {tail : Bool}
  {ns : List Node} {ts : Stream} {ρ : Env} {ps : List Piece} {name : JSString}

inductive Declaration where
  | identifier (constant : Bool) (n : JSString)
  | pattern (constant : Bool) (p : IR.Pattern)
  | resource (async : Bool) (n : JSString)

def keyword (constant : Bool) : List Nat :=
  if constant then [99,111,110,115,116] else [108,101,116]

def Declaration.parts : Declaration → List Piece
  | .identifier constant n => [.word (keyword constant),.name n]
  | .pattern constant p => [.word (keyword constant),.pattern (.binding p)]
  | .resource false n => [.word [117,115,105,110,103],.name n]
  | .resource true n => [.word [97,119,97,105,116],.word [117,115,105,110,103],.name n]

def Declaration.target (strict : Bool) : Declaration → IR.ForTarget
  | .identifier constant n => .lexical n constant strict none
  | .pattern constant p => .lexicalPattern p.names constant none p
  | .resource async n => .lexical n true strict (some (if async then .async else .sync))

def Declaration.invalid : Declaration → Bool
  | .identifier _ n | .resource _ n => n == lit "let"
  | .pattern _ p => p.names.contains (lit "let") || !decide p.names.Nodup

theorem declaration_names (d : Declaration) :
    d.invalid = false ↔ validLexicalNames (d.target cfg.strict).names = true := by
  have eq : lit "let" = StatementErrors.letName := rfl
  cases d <;> simp [Declaration.invalid,Declaration.target,IR.ForTarget.names,validLexicalNames,eq,ne_comm]
  all_goals first | exact not_congr (Iff.intro Subtype.ext (congrArg Subtype.val)) | intro _; exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩

theorem compile_binding (p : Piece)
    (children : pieces r opts .ForBinding ns path cfg tail = .ok [p]) :
    compile r opts (.production .ForBinding ts ρ ns) path cfg tail = .ok p := by
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts _ ns path cfg tail
    rw [children]
  cases p <;> rfl

theorem compile_declaration (d : Declaration)
    (children : pieces r opts .ForDeclaration ns path cfg tail = .ok d.parts) :
    compile r opts (.production .ForDeclaration ts ρ ns) path cfg tail =
      if d.invalid then .error .syntaxError else .ok (.forDecl (d.target cfg.strict)) := by
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts _ ns path cfg tail
    rw [children]
  rcases d with ⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩ <;> rfl

end Ecma262.Runtime.ForOfAudit
