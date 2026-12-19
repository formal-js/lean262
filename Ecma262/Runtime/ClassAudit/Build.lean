module

public import Ecma262.Runtime.ClassAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces slot Slot)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {cfg source : Config} {opts : Options} {path : List Nat}
    {tail : Bool} {nt : NT} {ps : List Piece} {node : Node}
    {ts : Stream} {params : List Argument}

def keyPart : IR.MethodKey → Piece
  | .property name => .part (.literal (.propertyName name))
  | .privateIdentifier name => .part (.name name true)

inductive Input : Slot → Piece → Prop
  | terminal : Input (.word text) (.word text)
  | binding : Input (.call .BindingIdentifier) (.name n)
  | tail : Input (.call .ClassTail) (.classTail h es)
  | heritage : Input (.call .ClassHeritage) (.expr base)
  | base : Input (.call .LeftHandSideExpression) (.expr base)
  | body : Input (.call .ClassBody) (.elements es)
  | list : Input (.call .ClassElementList) (.elements es)
  | element : Input (.call .ClassElement) (.elements [e])
  | method : Input (.call .MethodDefinition) (.member (.method tree name kind))
  | generator : Input (.call .MethodDefinition) (.member (.generatorMethod tree name))
  | field : Input (.call .FieldDefinition) (.member (.field k init site))
  | block : Input (.call .ClassStaticBlock) (.member (.block b site))
  | key : Input (.call .ClassElementName) (keyPart k)
  | init : Input (.call .Initializer) (.expr e)
  | staticBody : Input (.call .ClassStaticBlockBody) (.body body)
  | staticList : Input (.call .ClassStaticBlockStatementList) (.body body)
  | listItems : Input (.call .StatementList) (.items items)

inductive Inputs : List Slot → List Piece → Prop
  | nil : Inputs [] []
  | cons (head : Input x p) (tail : Inputs xs rest) : Inputs (x :: xs) (p :: rest)

private theorem Inputs.pop (h : Inputs (x :: xs) ps) :
    ∃ p rest, ps = p :: rest ∧ Input x p ∧ Inputs xs rest := by
  cases h with
  | cons head tail => exact ⟨_,_,rfl,head,tail⟩

theorem Inputs.length (ok : Inputs slots ps) : slots.length = ps.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def syntaxTree (r : Realm) (cfg : Config) (node : Node) (h : Option IR.Exp)
    (es : List IR.ClassElement) : ClassSyntax :=
  ⟨sourceText node.span,h.map (·.denote r),es.map (·.denote r),.ofConfig {cfg with strict := true}⟩

theorem syntaxTree_eq (r : Realm) (cfg : Config) (node : Node) (h : Option IR.Exp)
    (es : List IR.ClassElement) :
    syntaxTree r cfg node h es =
      IR.classSyntax r (sourceText node.span) h es (.ofConfig {cfg with strict := true}) := rfl

def body (cfg : Config) (node : Node) (h : Option IR.Exp) (es : List IR.ClassElement)
    (name : Option JSString) : ScriptBody :=
  {code := .classDeclaration (sourceText node.span) h es (.ofConfig {cfg with strict := true}) name,
   lexical := [⟨name.getD syntheticDefault,false⟩]}

/-- A class declaration evaluates its ClassSyntax, with the heritage denoted. -/
theorem body_run (r : Realm) (cfg : Config) (node : Node) (h : Option IR.Exp)
    (es : List IR.ClassElement) (name : Option JSString) :
    (body cfg node h es name).run r = classDeclarationEvaluation r (syntaxTree r cfg node h es) name :=
  rfl

abbrev kw : Piece := .word [99,108,97,115,115]
abbrev st : Piece := .word [115,116,97,116,105,99]
def bindingPiece : Option JSString → List Piece
  | none => []
  | some n => [.name n]

inductive Build (r : Realm) (cfg : Config) (node : Node) (path : List Nat) :
    NT → List Piece → Piece → Prop
  | decl (n : Option JSString) : Build r cfg node path .ClassDeclaration
      (kw :: bindingPiece n ++ [.classTail h es]) (.body (body cfg node h es n))
  | expr (n : Option JSString) : Build r cfg node path .ClassExpression
      (kw :: bindingPiece n ++ [.classTail h es])
      (.expr (classExpression (sourceText node.span) h es (.ofConfig {cfg with strict := true}) n))
  | noBody : Build r cfg node path .ClassTail [.word [123],.word [125]] (.classTail none [])
  | plain : Build r cfg node path .ClassTail
      [.word [123],.elements es,.word [125]] (.classTail none es)
  | extendsOnly : Build r cfg node path .ClassTail
      [.expr base,.word [123],.word [125]] (.classTail (some base.code) [])
  | extendsBody : Build r cfg node path .ClassTail
      [.expr base,.word [123],.elements es,.word [125]] (.classTail (some base.code) es)
  | heritage : Build r cfg node path .ClassHeritage
      [.word [101,120,116,101,110,100,115],.expr base] (.expr base)
  | classBody : Build r cfg node path .ClassBody [.elements es] (.elements es)
  | one : Build r cfg node path .ClassElementList [.elements [e]] (.elements [e])
  | snoc : Build r cfg node path .ClassElementList
      [.elements es,.elements [e]] (.elements (es ++ [e]))
  | bare : Build r cfg node path .ClassElement [.member m] (.elements [⟨node,m⟩])
  | staticMethod : Build r cfg node path .ClassElement [st,.member m] (.elements [⟨node,m⟩])
  | field : Build r cfg node path .ClassElement [.member m,.word [59]] (.elements [⟨node,m⟩])
  | staticField : Build r cfg node path .ClassElement
      [st,.member m,.word [59]] (.elements [⟨node,m⟩])
  | empty : Build r cfg node path .ClassElement [.word [59]] (.elements [⟨node,.empty⟩])
  | noInit : Build r cfg node path .FieldDefinition [keyPart k] (.member (.field k none path))
  | init (atOne : node.children[1]? = some init) : Build r cfg node path .FieldDefinition
      [keyPart k,.expr e] (.member (.field k (some init) path))
  | block (atTwo : node.children[2]? = some code) : Build r cfg node path .ClassStaticBlock
      [st,.word [123],.body b,.word [125]] (.member (.block code path))
  | staticBody : Build r cfg node path .ClassStaticBlockBody [.body b] (.body b)
  | noStatements : Build r cfg node path .ClassStaticBlockStatementList []
      (.body {code := .done (.normal (some .undefined))})
  | statements : Build r cfg node path .ClassStaticBlockStatementList
      [.items items] (.body (ScriptBody.list items))

theorem built {p : Piece} (ok : Build r cfg node path nt ps p) :
    classPiece r (strictFor nt cfg) node path nt ps = .ok p := by
  cases ok with
  | decl n | expr n => cases n <;> rfl
  | noInit => rename_i k; cases k <;> rfl
  | init atOne =>
    rename_i init k e
    cases k <;> simp only [classPiece,atOne] <;> rfl
  | block atTwo => simp only [classPiece,atTwo]; rfl
  | _ => rfl


theorem typed (form : Form nt slots) (inputs : Inputs slots ps)
    (count : node.children.length = ps.length) (r : Realm) (cfg : Config) (path : List Nat) :
    ∃ out, Build r cfg node path nt ps out := by
  cases form
  all_goals
    first
    | obtain ⟨_,_,rfl,head,tail1⟩ := Inputs.pop inputs
      cases head
    | cases inputs
  all_goals try
    first
    | obtain ⟨_,_,rfl,head,tail2⟩ := Inputs.pop tail1
      cases head
    | cases tail1
  all_goals try
    first
    | obtain ⟨_,_,rfl,head,tail3⟩ := Inputs.pop tail2
      cases head
    | cases tail2
  all_goals try
    first
    | obtain ⟨_,_,rfl,head,tail4⟩ := Inputs.pop tail3
      cases head
      cases tail4
    | cases tail3
  · exact ⟨_,.decl (some _)⟩
  · exact ⟨_,.decl none⟩
  · exact ⟨_,.expr none⟩
  · exact ⟨_,.expr (some _)⟩
  · exact ⟨_,.noBody⟩
  · exact ⟨_,.plain⟩
  · exact ⟨_,.extendsOnly⟩
  · exact ⟨_,.extendsBody⟩
  · exact ⟨_,.heritage⟩
  · exact ⟨_,.classBody⟩
  · exact ⟨_,.one⟩
  · exact ⟨_,.snoc⟩
  · exact ⟨_,.bare⟩
  · exact ⟨_,.bare⟩
  · exact ⟨_,.staticMethod⟩
  · exact ⟨_,.staticMethod⟩
  · exact ⟨_,.field⟩
  · exact ⟨_,.staticField⟩
  · exact ⟨_,.bare⟩
  · exact ⟨_,.empty⟩
  · exact ⟨_,.noInit⟩
  · exact ⟨_,.init (List.getElem?_eq_getElem (by simp [count]))⟩
  · exact ⟨_,.block (List.getElem?_eq_getElem (by simp [count]))⟩
  · exact ⟨_,.staticBody⟩
  · exact ⟨_,.noStatements⟩
  · exact ⟨_,.statements⟩


/-- Every classPiece branch admitted by the generated grammar and
child types returns a syntax object, including the exact code node
and site of an initializer or static block. -/
theorem parsed (symbol : nt ∈ symbols) (notName : nt ≠ .ClassElementName)
    (d : Parse source nt params ts) (valid : Checked cfg nt (root d))
    (children : pieces r opts nt (root d).children path (strictFor nt cfg) tail = .ok ps)
    (types : Inputs ((root d).children.map slot) ps) :
    ∃ out, Build r cfg (root d) path nt ps out ∧
      compile r opts (root d) path cfg tail = .ok out := by
  have count : (root d).children.length = ps.length := by simpa using types.length
  obtain ⟨out,rule⟩ := typed (shape symbol d) types count r cfg path
  refine ⟨_,rule,?_⟩
  cases d with
  | call _ _ _ _ more =>
    cases more
    exact (compile_at _ symbol notName valid children).trans (built rule)

end Ecma262.Runtime.ClassAudit
