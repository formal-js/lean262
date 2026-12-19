module

public import Ecma262.Grammar.Contains
public import Ecma262.Grammar.Declarations
public import Ecma262.Grammar.Labels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar

namespace Classes

def constructorName : JSString := ⟨[99,111,110,115,116,114,117,99,116,111,114],by decide⟩
def prototypeName : JSString := ⟨[112,114,111,116,111,116,121,112,101],by decide⟩
def privateConstructor : JSString := ⟨35 :: constructorName.val,by decide⟩
def argumentsName : JSString := ⟨[97,114,103,117,109,101,110,116,115],by decide⟩

def child (node : Node) (nt : NT) : Option Node :=
  node.children.find? fun c => c.symbol == some nt

/-- The ordinary and accessor productions introduce the name directly.
Generator and async methods introduce it through a chain production. -/
def definition (node : Node) : Node :=
  let defn := if node.symbol == some .ClassElement then
      ((child node .MethodDefinition).or (child node .FieldDefinition)).getD node
    else node
  match defn with
  | .production .MethodDefinition _ _ [inner] => inner
  | _ => defn

def elementName (node : Node) : Option Node :=
  if node.symbol == some .ClassElementName then some node
  else child (definition node) .ClassElementName

def privateToken (node : Node) : Option Node := do
  child (← elementName node) .PrivateIdentifier

/-- Keep the numerical derivation until the specification's choice of
decimal rounding and admissible shortest output have been applied. -/
inductive PropertyName where
  | text (name : JSString)
  | numeric (literal : Node)
  | oversized (units : Units) (large : 2^53 ≤ units.length)

/-- A non-computed literal still contributes a position to the
prototype list when its decoded units have no String representation.
It cannot match any of the fixed names in the class early errors. -/
def PropertyName.decoded (units : Units) : PropertyName :=
  if h : units.length < 2^53 then .text ⟨units,h⟩ else .oversized units (Nat.le_of_not_lt h)

def propertyName (node : Node) : Option PropertyName := do
  let property ← child (← elementName node) .PropertyName
  let literal ← child property .LiteralPropertyName
  match literal.children with
  | [t@(.token .IdentifierName ..)] => return .decoded ((← identifierCodePoints t).flatMap UTF16.encode)
  | [t@(.token .StringLiteral ..)] => return .decoded (← stringUnits t)
  | [.token .NumericLiteral _ [tree]] => return .numeric tree
  | _ => none

def PropertyName.Renders (choice : NumericText.Choice) (key : PropertyName) (out : JSString) : Prop :=
  match key with
  | .text name => name = out
  | .oversized .. => False
  | .numeric tree =>
    match numericValue choice tree with
    | some (.number n) => Number.ToString n decimal out
    | some (.bigint i) => BigInt.ToString i decimal out
    | _ => False

def hasText (key : PropertyName) (target : JSString) : Bool :=
  match key with
  | .text name => name == target
  | .numeric _ | .oversized .. => false

def named (node : Node) (target : JSString) : Bool :=
  (propertyName node).any (hasText · target)

end Classes

open Classes

/-- Flatten this class's direct list only. Nested classes, including
ones in heritage, keys and initializers, have separate element lists. -/
def classElements (tree : Node) : List Node :=
  tree.fold fun node below =>
    match node.symbol with
    | some .ClassDeclaration | some .ClassExpression | some .ClassTail
    | some .ClassBody | some .ClassElementList => below.flatten
    | some .ClassElement => [node]
    | _ => []

def isStatic (element : Node) : Bool :=
  match element.children with
  | [.production .ClassStaticBlock ..] => true
  | word@(.terminal _) :: _ => word.text == [115,116,97,116,105,99]
  | _ => false

inductive ClassElementKind where
  | constructorMethod | nonConstructorMethod | empty
  deriving DecidableEq

def classElementKind (element : Node) : ClassElementKind :=
  match element.children with
  | [.terminal _] => .empty
  | [.production .MethodDefinition ..] =>
    if named element constructorName then .constructorMethod else .nonConstructorMethod
  | _ => .nonConstructorMethod

def constructorMethod (tree : Node) : Option Node :=
  (classElements tree).find? fun element => classElementKind element == .constructorMethod

def nonConstructorElements (tree : Node) : List Node :=
  (classElements tree).filter fun element => classElementKind element == .nonConstructorMethod

def prototypeKeys (tree : Node) : List Classes.PropertyName :=
  (classElements tree).filterMap fun element =>
    if isStatic element then none else propertyName element

def Classes.RenderList (choice : NumericText.Choice) : List Classes.PropertyName → List JSString → Prop
  | [], [] => True
  | key :: ks, name :: ns => key.Renders choice name ∧ RenderList choice ks ns
  | _, _ => False

/-- PrototypePropertyNameList is relational because Number::toString
can allow different shortest strings. Numeric keys retain their position. -/
def PrototypePropertyNameList (choice : NumericText.Choice) (tree : Node)
    (names : List JSString) : Prop :=
  Classes.RenderList choice (prototypeKeys tree) names

def specialMethod (method : Node) : Bool :=
  match method.children with
  | .production .ClassElementName .. :: _ => false
  | _ => true

def classHasDirectSuper (method : Node) : Bool :=
  (definition method).children.any fun node =>
    match node.symbol with
    | some .UniqueFormalParameters | some .PropertySetParameterList
    | some .FunctionBody | some .GeneratorBody | some .AsyncFunctionBody
    | some .AsyncGeneratorBody => containsNonterminal node .SuperCall
    | _ => false

def containsArguments (tree : Node) : Bool :=
  tree.fold fun node below =>
    match node with
    | .production .IdentifierReference _ _ [.production .Identifier ..] =>
      identifierStringValue node == some argumentsName
    | .production .MethodDefinition _ _ [_] => below.any id
    | .production .MethodDefinition .. | .production .GeneratorMethod ..
    | .production .AsyncMethod .. | .production .AsyncGeneratorMethod .. =>
      (node.children.zip below).any fun (c,found) => c.symbol == some .ClassElementName && found
    | .production nt .. => !Contains.ordinaryOrGenerator nt && below.any id
    | _ => false

/-- On the domain of PrivateBoundIdentifiers the StringValue of each
PrivateIdentifier exists. Invalid escapes are rejected by validClassElement. -/
def privateBoundIdentifiers (tree : Node) : List JSString :=
  let sources := match tree.symbol with
    | some .ClassBody | some .ClassElementList => classElements tree
    | _ => [tree]
  sources.filterMap fun node => (privateToken node).bind identifierStringValue

/-- Private declarations become visible throughout the body, including
computed keys and nested functions. The heritage is outside this scope. -/
def allPrivateIdentifiersValid (tree : Node) : List JSString → Bool :=
  tree.fold fun node below names =>
    match node with
    | .production .ClassBody .. =>
      let extended := names ++ privateBoundIdentifiers node
      below.all (· extended)
    | .production .MemberExpression .. | .production .CallExpression ..
    | .production .OptionalChain .. | .production .RelationalExpression .. =>
      (node.children.zip below).all fun (c,visit) =>
        if c.symbol == some .PrivateIdentifier then
          (identifierStringValue c).any names.contains
        else visit names
    | .production .. => below.all (· names)
    | _ => true

namespace Classes

inductive Accessor where
  | getter | setter
  deriving DecidableEq

def accessor (element : Node) : Option Accessor := do
  let method ← child element .MethodDefinition
  let .terminal ts :: .production .ClassElementName .. :: _ := method.children | none
  match spelling ts with
  | [103,101,116] => some .getter
  | [115,101,116] => some .setter
  | _ => none

structure Binding where
  name : JSString
  access : Option Accessor
  isStatic : Bool

def privateBinding (element : Node) : Option Binding := do
  return ⟨← identifierStringValue (← privateToken element), accessor element, isStatic element⟩

def validPrivateBindings (bindings : List Binding) : Bool :=
  bindings.all fun b =>
    match bindings.filter (·.name == b.name) with
    | [_] => true
    | [a,c] => a.isStatic == c.isStatic && a.access.isSome && c.access.isSome && a.access != c.access
    | _ => false

end Classes

def validClassStaticBlockBody (body : Node) : Bool := Id.run do
  let some stmts := child body .ClassStaticBlockStatementList | return false
  let .ok lexical := lexicallyDeclaredNames stmts | return false
  let .ok variables := varDeclaredNames stmts | return false
  return decide lexical.Nodup && !lexical.any variables.contains &&
    !containsDuplicateLabels stmts [] && !containsUndefinedBreakTarget stmts [] &&
    !containsUndefinedContinueTarget stmts [] [] && !containsArguments stmts &&
    !containsNonterminal stmts .SuperCall && !containsSymbol stmts (.terminal "await")

def validClassElement (element : Node) : Bool := Id.run do
  if let some block := child element .ClassStaticBlock then
    return (child block .ClassStaticBlockBody).any validClassStaticBlockBody
  if let some token := privateToken element then
    let some name := identifierStringValue token | return false
    if name == privateConstructor then return false
  let static := isStatic element
  if static && named element prototypeName then return false
  let ctor := named element constructorName
  if let some method := child element .MethodDefinition then
    if !static && ctor then return !specialMethod method
    return !classHasDirectSuper method
  if let some field := child element .FieldDefinition then
    if ctor then return false
    if let some initializer := child field .Initializer then
      return !containsArguments initializer && !containsNonterminal initializer .SuperCall
  return true

def validClassBody (body : Node) : Bool :=
  let elements := classElements body
  decide ((prototypeKeys body).countP (hasText · constructorName) ≤ 1) &&
    Classes.validPrivateBindings (elements.filterMap privateBinding) &&
    elements.all validClassElement

/-- The class-specific early errors of one ClassTail. Apply at each
ClassTail in the refined tree, in addition to the general strict-mode,
method, lexical and statement early errors. -/
def validClassTail (tail : Node) : Bool :=
  match child tail .ClassBody with
  | none => true
  | some body =>
    validClassBody body &&
      ((child tail .ClassHeritage).isSome || !(constructorMethod body).any classHasDirectSuper)

end Ecma262.Grammar

namespace Ecma262.Grammar.Classes

/-- Decimal keys cannot spell either of the two distinguished class
names. Prove this for all allowed roundings and every shortest numeral,
so the executable early errors need no arbitrary rounding convention. -/
private theorem decimal_excludes (c : Unit16) (hc : c = 99 ∨ c = 112) (n : Nat) :
    c ∉ digits decimal n := by
  have last : c ≠ digit ⟨n % 10,by omega⟩ := by
    intro h
    have e := congrArg Fin.val h
    simp only [digit, show n % 10 < 10 by omega, ite_true] at e
    rcases hc with rfl|rfl
    · change 99 = 48 + n % 10 at e; omega
    · change 112 = 48 + n % 10 at e; omega
  rw [digits]
  split
  · exact fun h => last (List.mem_singleton.mp h)
  · exact List.not_mem_append (decimal_excludes c hc (n / 10))
      (fun h => last (List.mem_singleton.mp h))
termination_by n
decreasing_by unfold decimal at *; simp only at *; omega

private theorem formatted_excludes (c : Unit16) (hc : c = 99 ∨ c = 112) (w : Number.Numeral) :
    c ∉ w.format decimal := by
  have ds := decimal_excludes c hc w.s
  have exp := decimal_excludes c hc (w.n-1).natAbs
  have tk (i : Nat) : c ∉ (digits decimal w.s).take i :=
    fun h => ds (List.mem_of_mem_take h)
  have dr (i : Nat) : c ∉ (digits decimal w.s).drop i :=
    fun h => ds (List.mem_of_mem_drop h)
  unfold Number.Numeral.format
  dsimp only
  repeat' split
  all_goals rcases hc with rfl|rfl <;>
    simp [List.mem_replicate, ds, exp, tk, dr] <;> simpa using dr 1

private theorem number_excludes (c : Unit16) (hc : c = 99 ∨ c = 112)
    {n : Number} {name : JSString} (h : Number.ToString n decimal name) : c ∉ name.val := by
  cases n with
  | nan => rw [show name.val = [78,97,78] from h]; rcases hc with rfl|rfl <;> decide
  | inf sign =>
    simp only [Number.ToString] at h
    rw [h]
    cases sign <;> rcases hc with rfl|rfl <;> decide
  | finite sign m =>
    simp only [Number.ToString] at h
    split at h
    · rw [h]; rcases hc with rfl|rfl <;> decide
    · obtain ⟨w,_,_,eq⟩ := h
      rw [eq]
      exact List.not_mem_append (by cases sign <;> rcases hc with rfl|rfl <;> decide)
        (formatted_excludes c hc w)

private theorem bigint_excludes (c : Unit16) (hc : c = 99 ∨ c = 112)
    {n : Int} {name : JSString} (h : BigInt.ToString n decimal name) : c ∉ name.val := by
  rw [show name.val = BigInt.render n decimal from h]
  unfold BigInt.render
  exact List.not_mem_append (by split <;> rcases hc with rfl|rfl <;> decide)
    (decimal_excludes c hc _)

theorem hasText_correct {choice : NumericText.Choice} {key : PropertyName} {out target : JSString}
    (renders : key.Renders choice out) (h : target = constructorName ∨ target = prototypeName) :
    hasText key target = (out == target) := by
  cases key with
  | oversized _ _ => exact False.elim renders
  | text name =>
    change name = out at renders
    rw [renders]; rfl
  | numeric literal =>
    have neq : out ≠ target := by
      intro eq
      subst target
      have forbidden : ∃ c : Unit16, (c = 99 ∨ c = 112) ∧ c ∈ out.val := by
        rcases h with rfl|rfl
        · exact ⟨99, Or.inl rfl, by decide⟩
        · exact ⟨112, Or.inr rfl, by decide⟩
      obtain ⟨c,hc,mem⟩ := forbidden
      simp only [PropertyName.Renders] at renders
      split at renders
      · exact number_excludes c hc renders mem
      · exact bigint_excludes c hc renders mem
      · exact renders
    simp only [hasText, beq_eq_false_iff_ne.mpr neq]

theorem count_constructor {choice : NumericText.Choice} {keys : List PropertyName}
    {names : List JSString} (renders : RenderList choice keys names) :
    keys.countP (hasText · constructorName) = names.count constructorName := by
  induction keys generalizing names with
  | nil => cases names <;> simp_all [RenderList]
  | cons k ks ih =>
    cases names with
    | nil => simp [RenderList] at renders
    | cons s ss =>
      rw [RenderList] at renders
      rw [List.countP_cons, List.count_cons, ih renders.2, hasText_correct renders.1 (Or.inl rfl)]

end Ecma262.Grammar.Classes
