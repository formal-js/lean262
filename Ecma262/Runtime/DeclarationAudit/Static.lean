module

public import Ecma262.Runtime.DeclarationAudit.Grammar
public import Ecma262.Runtime.Script

@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit
open Grammar Grammar.Declarations ScriptSyntax

def keyword : Declarations.Kind → List Nat
  | .mutable => letWord
  | .constant => constWord
  | .resource | .asyncResource => usingWord

def productionNT : Declarations.Kind → NT
  | .mutable | .constant => .LexicalDeclaration
  | .resource => .UsingDeclaration
  | .asyncResource => .AwaitUsingDeclaration

def disposing : Declarations.Kind → Bool
  | .resource | .asyncResource => true
  | _ => false

def mode (r : Realm) : Declarations.Kind → Option DisposeKind
  | .resource => some .sync
  | .asyncResource => some (.asyncDispose (wrapDisposeMethod r))
  | _ => none

/-- The DisposeCapability hint as lowered data. -/
def disposal : Declarations.Kind → Option IR.Dispose
  | .resource => some .sync
  | .asyncResource => some .async
  | _ => none

theorem disposal_denote (r : Realm) (k : Declarations.Kind) :
    IR.Dispose.denoteOpt r (disposal k) = mode r k := by
  cases k <;> rfl

def constant (k : Declarations.Kind) := k != .mutable

/-- The await-using head is the result of the required supplemental
parse. Unlike the primary cover, it has both keywords as terminals. -/
inductive Head : Declarations.Kind → Node → Prop
  | letHead (word : spelling ts = letWord) :
      Head .mutable (.production .LetOrConst span ρ [.terminal ts])
  | constHead (word : spelling ts = constWord) :
      Head .constant (.production .LetOrConst span ρ [.terminal ts])
  | resource (word : spelling ts = usingWord) : Head .resource (.terminal ts)
  | asyncResource (a : spelling first = awaitWord) (u : spelling last = usingWord) :
      Head .asyncResource (.production .AwaitUsingDeclarationHead span ρ [.terminal first,.terminal last])

theorem refined_head (d : Parse c .AwaitUsingDeclarationHead [] ts) :
    Head .asyncResource (root d) := by
  obtain ⟨a,u,_,word,usingWord,_,tree⟩ := await_head d
  rw [tree]
  exact .asyncResource (by simpa [spelling] using word) (by simpa [spelling] using usingWord)

def inner (k : Declarations.Kind) (span : Stream) (ρ : Env) (head bindings : Node) (semi : Stream) :=
  Node.production (productionNT k) span ρ [head,bindings,.terminal semi]

def names (xs : BindingList) := xs.flatMap Prod.fst

def missing (xs : BindingList) := xs.any fun x => match x.2 with
  | .identifier _ none => true
  | _ => false

def accepted (k : Declarations.Kind) (xs : BindingList) : Bool :=
  StatementErrors.validLexicalNames (names xs) && !(constant k && missing xs)

theorem accepted_iff :
    accepted k xs = true ↔
      lit "let" ∉ names xs ∧ (names xs).Nodup ∧ (constant k = true → missing xs = false) := by
  change accepted k xs = true ↔ StatementErrors.letName ∉ names xs ∧ _
  simp [accepted,StatementErrors.validLexicalNames,and_assoc]
  cases constant k <;> simp

def lexicalBody (strict : Bool) (k : Declarations.Kind) (xs : BindingList) : ScriptBody :=
  {code := .lexical strict (disposal k) (bindingItems xs),
   lexical := (names xs).map fun n => ⟨n,constant k⟩,
   usingDecl := disposing k,
   blockScope := some [.lexical (names xs) (constant k)]}

variable {k : Declarations.Kind} {span ts semi : Stream} {ρ env : Env} {head : Node}
  {children : List Node} {xs : BindingList}

theorem kind_of_head (shape : Head k head) :
    declarationKind (inner k span ρ head (.production .BindingList ts env children) semi) = .ok k := by
  cases shape
  case resource | asyncResource => rfl
  case letHead word | constHead word =>
    conv => lhs; whnf
    simp only [Node.text,Node.span,word]
    rfl

theorem static_kind (shape : Head k head) :
    let decl := inner k span ρ head (.production .BindingList ts env children) semi
    isConstantDeclaration decl = .ok (constant k) ∧
    isUsingDeclaration decl = .ok (k == .resource) ∧
    isAwaitUsingDeclaration decl = .ok (k == .asyncResource) ∧
    boundNames decl = boundNames (.production .BindingList ts env children) := by
  simp only [isConstantDeclaration,isUsingDeclaration,isAwaitUsingDeclaration,kind_of_head shape]
  cases shape <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- The static attributes of a compiled binding list. The flag refers
only to a missing initializer at this lexical binding level. -/
structure Attributes (list : Node) (xs : BindingList) : Prop where
  bound : boundNames list = .ok (names xs)
  absent : StatementErrors.missingInitializer list = missing xs

theorem check_lexical (shape : Head k head)
    (attrs : Attributes (.production .BindingList ts env children) xs) :
    StatementErrors.checkLexical (inner k span ρ head (.production .BindingList ts env children) semi) =
      if accepted k xs then .ok () else .error .syntaxError := by
  let list := Node.production .BindingList ts env children
  let decl := inner k span ρ head list semi
  have eq : StatementErrors.checkLexical decl = (do
      unless StatementErrors.validLexicalNames (← boundNames list) do throw .syntaxError
      if (← isConstantDeclaration decl) && StatementErrors.missingInitializer list then
        throw .syntaxError) := by
    unfold decl list
    cases shape <;> rfl
  change StatementErrors.checkLexical decl = _
  rw [eq]
  unfold decl list
  rw [attrs.bound,(static_kind shape).1,attrs.absent]
  unfold accepted
  simp only [Bind.bind,Except.bind]
  cases StatementErrors.validLexicalNames (names xs) <;> cases constant k <;> cases missing xs <;> rfl

theorem missing_iff :
    missing xs = true ↔ ∃ ns n, (ns,IR.Binding.identifier n none) ∈ xs := by
  rw [missing,List.any_eq_true]
  constructor
  · rintro ⟨⟨ns,⟨n,_|v⟩|⟨e,p⟩⟩,mem,flag⟩ <;> first | exact ⟨ns,n,mem⟩ | contradiction
  · rintro ⟨ns,n,mem⟩
    exact ⟨_,mem,rfl⟩

/-- The second check, over the compiler's binding list, agrees exactly
with the source-level guard. No runtime error replaces an early error. -/
theorem lexical_translation (strict : Bool) :
    ScriptSyntax.lexical strict (keyword k) xs (k == .asyncResource) =
      if accepted k xs then .ok (.body (lexicalBody strict k xs)) else .error .syntaxError := by
  have usingEq : (keyword k == [117,115,105,110,103]) = disposing k := by cases k <;> rfl
  have constantEq : (disposing k || keyword k == [99,111,110,115,116]) = constant k := by
    cases k <;> rfl
  have modeEq : (if k == .asyncResource then some IR.Dispose.async
      else if disposing k then some IR.Dispose.sync else none) = disposal k := by cases k <;> rfl
  unfold ScriptSyntax.lexical
  simp only [usingEq,constantEq,modeEq]
  generalize eq : (xs.flatMap Prod.fst) = ns
  simp only [lexicalBody,accepted,StatementErrors.validLexicalNames,names,eq]
  change (if ns.Nodup then
    (if ns.contains StatementErrors.letName || constant k && missing xs then
      throw Syntax.Gap.syntaxError else pure (Piece.body _)) else _) = _
  split
  · rename_i yes
    rw [decide_eq_true yes]
    cases ns.contains StatementErrors.letName <;> cases constant k <;> cases missing xs <;> rfl
  · rename_i no
    simp only [decide_eq_false no,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
    rfl

end Ecma262.Runtime.DeclarationAudit
