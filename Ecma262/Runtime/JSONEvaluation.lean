module

public import Ecma262.Grammar.JSONText
public import Ecma262.Runtime.Laws
public import Ecma262.Runtime.JSONParse
public import Ecma262.Runtime.Statement
public import Ecma262.Runtime.LiteralObjects

@[expose] public section

namespace Ecma262.Runtime.JSON.LiteralEvaluation
open LiteralObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The operand of a value-producing expression, as in `IR.Code.denote`. -/
def operand (p : Program Value) : Evaluation := do return .value (← p)

def element (p : Program Value) : LiteralElement :=
  .single (operand p)

def member (field : JSString × Program Value) : LiteralDefinition :=
  .pair (textName field.1) (operand field.2) none

theorem bind_done (p : Program α) : Program.bind p Program.done = p := Program.bind_done p

theorem read_operand (r : Realm) (p : Program Value) :
    evalValue r (operand p) = p := by
  change Program.bind (Program.bind p (fun v => .done (.value v))) (getValue r) = p
  rw [Program.bind_assoc]
  exact bind_done p

theorem json_pair (r : Realm) (o : ObjectId) (name : JSString) (p : Program Value) :
    definePair r o (textName name) (operand p) none true =
      Program.bind p (createDataPropertyOrThrow o (.str name)) := by
  change Program.bind (evalValue r (operand p)) (createDataPropertyOrThrow o (.str name)) = _
  rw [read_operand]

theorem json_proto (items : List IR.Property) : duplicateProto items true = false := rfl

/-- The starting index is a parameter. It is
unbounded and no assumption is needed about successful index formatting,
definitions, or completion of any of the contained expressions. -/
def arrayTail (o : ObjectId) (start : Nat) (items : List (Program Value)) : Program Value := do
  for (item,i) in items.zipIdx start do
    let v ← item
    createDataPropertyOrThrow o (← indexKey i) v
  return .object o

theorem array_cons (o : ObjectId) (i : Nat) (p : Program Value)
    (items : List (Program Value)) :
    arrayTail o i (p :: items) =
      Program.bind p (fun v => Program.bind (indexKey i) fun k =>
        Program.bind (createDataPropertyOrThrow o k v) fun _ => arrayTail o (i+1) items) := by
  simp only [arrayTail,List.zipIdx_cons,List.forIn_cons,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  rfl

theorem accumulation_cons (r : Realm) (o : ObjectId) (i : Nat) (p : Program Value)
    (items : List LiteralElement) :
    arrayAccumulation r o i (element p :: items) =
      Program.bind p (fun v => Program.bind (indexKey i) fun k =>
        Program.bind (createDataPropertyOrThrow o k v) fun _ => arrayAccumulation r o (i+1) items) := by
  simp only [arrayAccumulation,List.foldlM_cons,element,read_operand,addElement,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  rfl

theorem array_tail (r : Realm) (o : ObjectId) (i : Nat) (items : List (Program Value)) :
    arrayTail o i items =
      Program.bind (arrayAccumulation r o i (items.map element)) (fun _ => .done (.object o)) := by
  induction items generalizing i with
  | nil => rfl
  | cons p items ih =>
    simp only [array_cons,List.map_cons,accumulation_cons,Program.bind_assoc,ih]

theorem array_eq (r : Realm) (items : List (Program Value)) :
    evalArray r items = arrayLiteral r (items.map element) := by
  change Program.bind (arrayCreate r 0) (fun o => arrayTail o 0 items) = _
  simp only [array_tail r]
  rfl

def objectTail (o : ObjectId) (fields : List (JSString × Program Value)) : Program Value := do
  for (k,p) in fields do
    createDataPropertyOrThrow o (.str k) (← p)
  return .object o

theorem object_cons (o : ObjectId) (name : JSString) (p : Program Value)
    (fields : List (JSString × Program Value)) :
    objectTail o ((name,p) :: fields) =
      Program.bind p (fun v => Program.bind (createDataPropertyOrThrow o (.str name) v)
        fun _ => objectTail o fields) := by
  simp only [objectTail,List.forIn_cons,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  rfl

theorem definitions_cons (r : Realm) (o : ObjectId) (name : JSString) (p : Program Value)
    (fields : List LiteralDefinition) :
    propertyDefinitionEvaluation r o (member (name,p) :: fields) true =
      Program.bind p (fun v => Program.bind (createDataPropertyOrThrow o (.str name) v)
        fun _ => propertyDefinitionEvaluation r o fields true) := by
  simp only [propertyDefinitionEvaluation,List.forIn_cons,member,json_pair,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  rfl

theorem object_tail (r : Realm) (o : ObjectId) (fields : List (JSString × Program Value)) :
    objectTail o fields =
      Program.bind (propertyDefinitionEvaluation r o (fields.map member) true)
        (fun _ => .done (.object o)) := by
  induction fields with
  | nil => rfl
  | cons pair fields ih =>
    obtain ⟨name,p⟩ := pair
    simp only [object_cons,List.map_cons,definitions_cons,Program.bind_assoc,ih]

theorem object_eq (r : Realm) (fields : List (JSString × Program Value)) :
    evalObject r fields = objectLiteral r (fields.map member) true := by
  change Program.bind (ordinaryObjectCreate (some r.objectProto)) (fun o => objectTail o fields) = _
  simp only [object_tail r]
  rfl

/-- Evaluate a projected JSON tree by the general ECMAScript literal
algorithms. The boolean is the ParseJSON context of every nested pair. -/
def literalTree (r : Realm) : Tree → Program Value :=
  Tree.fold (fun _ _ v => .done v)
    (fun _ items => arrayLiteral r (items.map element))
    (fun _ fields => objectLiteral r (fields.map member) true)

theorem tree_eq (r : Realm) (t : Tree) : evaluateTree r t = literalTree r t := by
  have arrays : evalArray r = fun items => arrayLiteral r (items.map element) :=
    funext (array_eq r)
  have objects : evalObject r = fun fields => objectLiteral r (fields.map member) true :=
    funext (object_eq r)
  unfold evaluateTree literalTree
  rw [arrays,objects]

theorem runs_iff (r : Realm) (t : Tree) (δ : Dispatch) (h h' : Heap) (res : Outcome Value) :
    Runs δ h (evaluateTree r t) h' res ↔ Runs δ h (literalTree r t) h' res := by
  rw [tree_eq]

theorem parsed (r : Realm) (s : JSString) (t : Tree)
    (doc : Parser.document r.options.roundUp s = some t) :
    parseJSON r s = (do return ⟨t,← literalTree r t⟩) := by
  unfold parseJSON
  rw [doc]
  change Program.bind (evaluateTree r t) (fun v => .done (ParseResult.mk t v)) = _
  rw [tree_eq]
  rfl

/- Connecting the expressions to the production translator. In the JSON
context ObjectLiteral uses the ParseJSON branch of objectParts, even
when an outer object had no "__proto__" member. -/
theorem primitive (r : Realm) (cfg : Grammar.Config) (sloppy : cfg.strict = false)
    (nt : Grammar.NT) (node : Grammar.Node)
    (kind : nt = .NullLiteral ∨ nt = .BooleanLiteral ∨ nt = .StringLiteral ∨ nt = .NumericLiteral)
    (value : Grammar.literalValue r.options.roundUp false node = some v) :
    Syntax.token r cfg nt node = .ok (Syntax.result (Syntax.literalCode node v)) := by
  rcases kind with rfl|rfl|rfl|rfl <;>
    simp [Syntax.token,sloppy,Grammar.validNumeric,Grammar.validString,value] <;> rfl

theorem negative (r : Realm) (cfg : Grammar.Config) (n : Number) :
    Syntax.production r cfg false .UnaryExpression
      [.word [45],Syntax.result (.literal (.number n))] =
      .ok (Syntax.result (.unary .minus (.literal (.number n)))) := rfl

/-- The negation of a numeric literal evaluates to the negated number. -/
theorem negative_eval (r : Realm) (n : Number) :
    (IR.Code.unary .minus (.literal (.number n)) : IR.Code).denote r =
      operand (.done (.number n.unaryMinus)) := rfl

theorem parentheses (r : Realm) (cfg : Grammar.Config) (c : IR.Code) :
    Syntax.production r cfg false .ParenthesizedExpression
      [.word [40],Syntax.result c,.word [41]] = .ok (Syntax.result c) := rfl

/-- A JSON text evaluates as an expression statement whose expression is the
value of its literal tree; it neither evaluates to a Reference Record nor
designates an anonymous function eligible for NamedEvaluation. -/
theorem expression_statement (r : Realm) (t : Tree) :
    expressionStatement r (operand (literalTree r t)) =
      Program.bind (evaluateTree r t) (fun v => .done (.normal (some v))) := by
  unfold expressionStatement
  rw [read_operand,tree_eq]
  rfl

/-! The lowering of JSON-shaped literals. The parts of a lowered JSON text
are IR code; a JSON value's code is never an anonymous function definition,
so its evaluation is GetValue of its denotation. -/

/-- A member of a lowered JSON object. -/
def memberCode (field : JSString × IR.Code) : IR.Property := .pair (.text field.1) field.2

/-- The value of lowered JSON code. -/
def valueOf (r : Realm) (c : IR.Code) : Program Value := evalValue r (c.denote r)

/-- Code is a JSON value: not an anonymous function definition. -/
def Plain (c : IR.Code) : Prop := c.anonymousFunction = false

theorem accumulation_values (r : Realm) (o : ObjectId) (i : Nat) (cs : List IR.Code) :
    arrayAccumulation r o i (cs.map fun c => .single (c.denote r)) =
      arrayAccumulation r o i ((cs.map (valueOf r)).map element) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,accumulation_cons,← ih]
    simp only [arrayAccumulation,List.foldlM_cons,addElement,valueOf,
      show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    rfl

theorem definitions_values (r : Realm) (o : ObjectId) (fields : List (JSString × IR.Code))
    (plain : ∀ f ∈ fields, Plain f.2) :
    propertyDefinitionEvaluation r o ((fields.map memberCode).map (IR.Property.denote r)) true =
      propertyDefinitionEvaluation r o ((fields.map fun f => (f.1,valueOf r f.2)).map member) true := by
  induction fields with
  | nil => rfl
  | cons f fields ih =>
    obtain ⟨name,c⟩ := f
    have none : c.named r = none := IR.Code.named_none (plain _ (.head _)) r
    simp only [List.map_cons,definitions_cons,← ih (fun g m => plain g (.tail _ m))]
    simp only [propertyDefinitionEvaluation,List.forIn_cons,memberCode,IR.Property.denote,
      IR.PropName.denote,none,definePair,textName,protoSetter,valueOf,
      show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    rfl

/-- The lowered array evaluates as the JSON array of its element values. -/
theorem array_denote (r : Realm) (cs : List IR.Code) :
    (IR.Code.array (cs.map .single)).denote r = operand (evalArray r (cs.map (valueOf r))) := by
  rw [array_eq]
  simp only [IR.Code.denote,IR.Element.denoteAll_eq,List.map_map,Function.comp_def,
    IR.Element.denote,arrayLiteral,accumulation_values]
  rfl

/-- The lowered JSON object evaluates as the JSON object of its member
values, with ParseJSON semantics for `__proto__`. -/
theorem object_denote (r : Realm) (fields : List (JSString × IR.Code))
    (plain : ∀ f ∈ fields, Plain f.2) :
    (IR.Code.object (fields.map memberCode) true).denote r =
      operand (evalObject r (fields.map fun f => (f.1,valueOf r f.2))) := by
  rw [object_eq]
  simp only [IR.Code.denote,IR.Property.denoteAll_eq,objectLiteral,definitions_values r _ fields plain]
  rfl

theorem empty_array (cfg : Grammar.Config) :
    production cfg .ArrayLiteral [.word [91],.word [93]] = .ok (Syntax.result (.array [])) := rfl

theorem first_element (cfg : Grammar.Config) (c : IR.Code) :
    production cfg .ElementList [Syntax.result c] = .ok (.literal (.elements [.single c])) := rfl

theorem next_element (cfg : Grammar.Config) (cs : List IR.Code) (c : IR.Code) :
    production cfg .ElementList
        [.literal (.elements (cs.map .single)),.word [44],Syntax.result c] =
      .ok (.literal (.elements ((cs ++ [c]).map .single))) := by rw [List.map_append]; rfl

theorem array_translation (cfg : Grammar.Config) (cs : List IR.Code) :
    production cfg .ArrayLiteral [.word [91],.literal (.elements (cs.map .single)),.word [93]] =
      .ok (Syntax.result (.array (cs.map .single))) := rfl

theorem empty_object :
    objectParts [.word [123],.word [125]] true = .ok (Syntax.result (.object [] true)) := rfl

theorem string_name (cfg : Grammar.Config) (name : JSString) :
    production cfg .LiteralPropertyName [Syntax.result (.literal (.string name))] =
      .ok (.literal (.propertyName (.text name))) := rfl

theorem string_member (cfg : Grammar.Config) (name : JSString) (c : IR.Code) :
    production cfg .PropertyDefinition
        [.literal (.propertyName (.text name)),.word [58],Syntax.result c] =
      .ok (.literal (.definition (memberCode (name,c)))) := rfl

theorem first_member (cfg : Grammar.Config) (f : JSString × IR.Code) :
    production cfg .PropertyDefinitionList [.literal (.definition (memberCode f))] =
      .ok (.literal (.definitions [memberCode f])) := rfl

theorem next_member (cfg : Grammar.Config) (fields : List (JSString × IR.Code))
    (f : JSString × IR.Code) :
    production cfg .PropertyDefinitionList
        [.literal (.definitions (fields.map memberCode)),.word [44],.literal (.definition (memberCode f))] =
      .ok (.literal (.definitions ((fields ++ [f]).map memberCode))) := by rw [List.map_append]; rfl

theorem object_translation (fields : List (JSString × IR.Code)) :
    objectParts [.word [123],.literal (.definitions (fields.map memberCode)),.word [125]] true =
      .ok (Syntax.result (.object (fields.map memberCode) true)) := rfl

/- The following state-level results complement program equality. They
identify the final property descriptor and prototype, accounting for
duplicate definitions at arbitrary positions. -/
def data (v : Value) : Property := ⟨.data v true,true,true⟩

def putField (a : Ordinary) (f : JSString × Value) : Ordinary := a.put (.str f.1) (data f.2)

def materialize (a : Ordinary) (fields : List (JSString × Value)) : Ordinary :=
  fields.foldl putField a

def Ready (a : Ordinary) : Prop :=
  a.extensible = true ∧ ∀ k p, a.own k = some p → p.configurable = true

theorem ready_create (proto : Option ObjectId) : Ready (Ordinary.create proto) := by
  simp [Ready,Ordinary.create]

theorem ready_put (a : Ordinary) (f : JSString × Value) (ok : Ready a) :
    Ready (putField a f) := by
  refine ⟨ok.1,?_⟩
  intro k p found
  by_cases e : k = .str f.1
  · simp [putField,Ordinary.put,e] at found
    exact found ▸ rfl
  · simp only [putField,Ordinary.put,e,↓reduceIte] at found
    exact ok.2 k p found

theorem define_ok (a : Ordinary) (k : JSString) (v : Value) (ok : Ready a) :
    a.defineOwnProperty (.str k) (dataDescriptor v) = (true,putField a (k,v)) := by
  cases h : a.own (.str k) with
  | none => simp only [Ordinary.defineOwnProperty,Descriptor.validate,h,ok.1,↓reduceIte]; rfl
  | some p =>
    have conf := ok.2 _ _ h
    simp only [Ordinary.defineOwnProperty,Descriptor.validate,Descriptor.allowed,h,conf,
      Bool.true_or,↓reduceIte]
    obtain ⟨f,e,c⟩ := p
    cases f <;> rfl

theorem materialized_proto (a : Ordinary) (fields : List (JSString × Value)) :
    (materialize a fields).prototype = a.prototype := by
  induction fields generalizing a with
  | nil => rfl
  | cons f fields ih => exact ih (putField a f)

theorem last_cons {α : Type u} (name k : JSString) (v : α) (fields : List (JSString × α)) :
    lastDefinition ((k,v) :: fields) name =
      (lastDefinition fields name).or (if k = name then some v else none) := by
  simp only [lastDefinition,List.reverse_cons,List.find?_append]
  cases fields.reverse.find? (fun field => field.1 == name) with
  | none =>
    by_cases e : k = name <;> simp [e]; exact fun h => e (Subtype.ext h)
  | some f => rfl

theorem materialized_own (a : Ordinary) (fields : List (JSString × Value)) (name : JSString) :
    (materialize a fields).own (.str name) =
      ((lastDefinition fields name).map data).or (a.own (.str name)) := by
  induction fields generalizing a with
  | nil => rfl
  | cons f fields ih =>
    obtain ⟨k,v⟩ := f
    change (materialize (putField a (k,v)) fields).own _ = _
    rw [ih,last_cons]
    cases lastDefinition fields name with
    | none =>
      by_cases e : k = name
      · subst k; simp [putField,Ordinary.put]
      · simp [putField,Ordinary.put,e,Ne.symm e]
    | some => rfl

/-- Actual evaluations of the RHSs interleaved with the corresponding
ordinary object updates. The postcondition on each RHS says that it left
the enclosing object intact. No restriction is put on its allocations. -/
inductive FieldRuns (r : Realm) (o : ObjectId) :
    Heap → Ordinary → List (JSString × Program Value) → Heap → List (JSString × Value) → Prop
  | nil : FieldRuns r o h a [] h []
  | cons (rhs : Runs (objectDispatch r) h p h' (.ok v))
      (preserved : h'.objects o = some {base := a})
      (tail : FieldRuns r o (h'.set o {base := putField a (k,v)}) (putField a (k,v)) ps h'' fs) :
      FieldRuns r o h a ((k,p) :: ps) h'' ((k,v) :: fs)

theorem field_runs (r : Realm) (o : ObjectId)
    (steps : FieldRuns r o h a ps h' fields)
    (live : h.objects o = some {base := a}) (ok : Ready a) :
    Runs (objectDispatch r) h (objectTail o ps) h' (.ok (.object o)) ∧
    h'.objects o = some {base := materialize a fields} := by
  induction steps with
  | nil => exact ⟨.done,live⟩
  | @cons h p mid v a k ps h' fs rhs preserved tail ih =>
    have follow := ih (Heap.get_set _ _ _) (ready_put _ _ ok)
    refine ⟨?_,follow.2⟩
    rw [object_cons]
    apply Runs.bind_normal rhs
    refine .step (.invoke preserved (body := saveChange o {base := a} (true,putField a (k,v))) ?_
      (.step (.write preserved) .done)) follow.1
    simp [objectDispatch,ordinaryBody,define_ok _ _ _ ok]

theorem object_runs (r : Realm) (o : ObjectId) (fresh : h.objects o = none)
    (steps : FieldRuns r o (h.set o {base := Ordinary.create (some r.objectProto)})
      (Ordinary.create (some r.objectProto)) ps h' fields) :
    Runs (objectDispatch r) h (objectLiteral r (ps.map member) true) h' (.ok (.object o)) ∧
    ∃ a : Ordinary, h'.objects o = some {base := a} ∧ a.prototype = some r.objectProto ∧
      ∀ k, a.own (.str k) = (lastDefinition fields k).map data := by
  have results := field_runs r o steps (Heap.get_set _ _ _) (ready_create _)
  rw [← object_eq]
  refine ⟨.step (.alloc fresh) results.1,_,results.2,materialized_proto _ _,?_⟩
  intro k
  rw [materialized_own]
  cases lastDefinition fields k <;> rfl

def programs (fields : List (JSString × Value)) : List (JSString × Program Value) :=
  fields.map (fun (k,v) => (k,.done v))

theorem value_steps (r : Realm) (o : ObjectId) (a : Ordinary) (fields : List (JSString × Value))
    (live : h.objects o = some {base := a}) :
    ∃ h', FieldRuns r o h a (programs fields) h' fields := by
  induction fields generalizing h a with
  | nil => exact ⟨_,.nil⟩
  | cons f fields ih =>
    obtain ⟨k,v⟩ := f
    obtain ⟨h',tail⟩ := ih (putField a (k,v)) (Heap.get_set h o {base := putField a (k,v)})
    exact ⟨h',.cons .done live tail⟩

theorem value_object (r : Realm) (o : ObjectId) (fields : List (JSString × Value))
    (fresh : h.objects o = none) :
    ∃ h' a, Runs (objectDispatch r) h (evalObject r (programs fields)) h' (.ok (.object o)) ∧
      h'.objects o = some {base := a} ∧ a.prototype = some r.objectProto ∧
      ∀ k, a.own (.str k) = (lastDefinition fields k).map data := by
  obtain ⟨h',steps⟩ := value_steps r o (Ordinary.create (some r.objectProto)) fields
    (Heap.get_set h o _)
  obtain ⟨run,a,result⟩ := object_runs r o fresh steps
  rw [object_eq]
  exact ⟨h',a,run,result⟩


namespace ArrayBoundary
open Grammar.JSONText

/-- Any positive number of nulls, in a list of comma-separated elements.
The scanner statement includes a suffix to allow extending the list. -/
theorem nulls (n : Nat) :
    ∃ (us : Units) (ts : Tokens) (items : List Tree),
      us.length = 5*n + 4 ∧ items.length = n + 1 ∧ Elements ts items ∧
      ∀ (choice : NumericText.Choice) (xs : Units) (ys : Tokens),
        Delimited xs → Scan choice xs ys → Scan choice (us ++ xs) (ts ++ ys) := by
  induction n with
  | zero =>
    refine ⟨(lit "null").val,[.literal (lit "null") .null],[.atom (lit "null") .null],
      rfl,rfl,.first .literal,?_⟩
    intro choice xs ys sep suffix
    exact .bare .null sep suffix
  | succ n ih =>
    obtain ⟨us,ts,items,width,count,valid,scan⟩ := ih
    refine ⟨us ++ 44 :: (lit "null").val,ts ++ [.comma,.literal (lit "null") .null],
      items ++ [.atom (lit "null") .null],?_,?_,.more valid .literal,?_⟩
    · rw [List.length_append,width]
      change 5*n + 4 + 5 = _
      omega
    · simp [count]
    · intro choice xs ys sep suffix
      rw [List.append_assoc,List.append_assoc]
      exact scan choice _ _ (.inr (.inr ⟨_,.comma⟩))
        (.punctuation .comma (.bare .null sep suffix))

theorem valid_array (n : Nat) (bound : 5*n + 6 < 2^53) :
    ∃ (s : JSString) (items : List Tree), items.length = n+1 ∧
      ∀ choice, Parser.document choice s = some (.array items) := by
  obtain ⟨us,ts,items,width,count,valid,scan⟩ := nulls n
  have fits : (91 :: us ++ [93]).length < 2^53 := by simp [width]; omega
  refine ⟨⟨_,fits⟩,items,count,?_⟩
  intro choice
  refine (document_tree _ _ _).mpr ⟨_,?_,.array valid⟩
  exact .punctuation .leftSquare
    (scan choice [93] [.rightSquare] (.inr (.inr ⟨_,.rightSquare⟩))
      (.punctuation .rightSquare .nil))

/-- The separate CreateJSONParseRecord assertion that the array length
equals the number of elements cannot hold for every accepted text if
the resulting Array satisfies its length invariant. This is independent
of which of the two equivalent evaluation algorithms is used. -/
theorem length_obstruction :
    ∃ (s : JSString) (items : List Tree),
      items.length = 2^32 ∧ (∀ choice, Parser.document choice s = some (.array items)) ∧
      ∀ (c : Cell) (length : Nat) (w : Bool), arrayLength c length w → length ≠ items.length := by
  obtain ⟨s,items,count,accepted⟩ := valid_array 4294967295 (by decide)
  refine ⟨s,items,count,accepted,?_⟩
  intro c length w ok
  exact Nat.ne_of_lt (count.symm ▸ ok.1)

theorem non_index : Ordinary.arrayIndex (key "4294967295") = none := rfl

theorem boundary_definition (r : Realm) (o : ObjectId) (c : Cell) (v : Value) :
    arrayDefine r o c (key "4294967295") (dataDescriptor v) =
      saveChange o c (c.base.defineOwnProperty (key "4294967295") (dataDescriptor v)) := rfl

end ArrayBoundary
end Ecma262.Runtime.JSON.LiteralEvaluation
