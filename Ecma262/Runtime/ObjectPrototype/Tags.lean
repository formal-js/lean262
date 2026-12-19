module

public import Ecma262.Runtime.ObjectBuiltins

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectPrototype
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

inductive Tag where
  | array | arguments | function | error | boolean | number | string | date | regexp | object
  deriving DecidableEq, Repr

def Tag.name : Tag → JSString
  | .array => lit "Array"
  | .arguments => lit "Arguments"
  | .function => lit "Function"
  | .error => lit "Error"
  | .boolean => lit "Boolean"
  | .number => lit "Number"
  | .string => lit "String"
  | .date => lit "Date"
  | .regexp => lit "RegExp"
  | .object => lit "Object"

/-- Tests are by slot presence, so a present slot whose initial value
is undefined also counts. IsArray is determined before this snapshot. -/
def Tag.present (c : Cell) (array : Bool) : Tag → Bool
  | .array => array
  | .arguments => c.parameterMap || c.undefinedSlots.contains "ParameterMap"
  | .function => c.callable
  | .error => c.errorData || c.undefinedSlots.contains "ErrorData"
  | .boolean => (match c.primitive with | some (.boolean _) => true | _ => false) ||
    c.undefinedSlots.contains "BooleanData"
  | .number => (match c.primitive with | some (.number _) => true | _ => false) ||
    c.undefinedSlots.contains "NumberData"
  | .string => (match c.flavor with | .string _ => true | _ => false) ||
    c.undefinedSlots.contains "StringData"
  | .date => c.dateValue.isSome || c.undefinedSlots.contains "DateValue"
  | .regexp => c.regExp.isSome || c.undefinedSlots.contains "RegExpMatcher"
  | .object => true

def order : List Tag :=
  [.array,.arguments,.function,.error,.boolean,.number,.string,.date,.regexp]

def first (c : Cell) (a : Bool) : List Tag → Tag
  | [] => .object
  | t :: ts => if Tag.present c a t then t else first c a ts

def fallback (c : Cell) (a : Bool) := (first c a order).name

private theorem boolean_test (p : Option Box) (test : Bool) (rest : JSString) :
    (match p with
      | some (.boolean _) => lit "Boolean"
      | _ => if test then lit "Boolean" else rest) =
    (if (match p with | some (.boolean _) => true | _ => false) || test
      then lit "Boolean" else rest) := by
  rcases p with _ | (_|_|_|_) <;> rfl

private theorem number_test (p : Option Box) (test : Bool) (rest : JSString) :
    (match p with
      | some (.number _) => lit "Number"
      | _ => if test then lit "Number" else rest) =
    (if (match p with | some (.number _) => true | _ => false) || test
      then lit "Number" else rest) := by
  rcases p with _ | (_|_|_|_) <;> rfl

private theorem string_test (p : Flavor) (test : Bool) (rest : JSString) :
    (match p with
      | .string _ => lit "String"
      | _ => if test then lit "String" else rest) =
    (if (match p with | .string _ => true | _ => false) || test
      then lit "String" else rest) := by
  cases p <;> rfl

theorem builtin (c : Cell) (a : Bool) : ObjectProto.builtinTag c a = fallback c a := by
  simp only [fallback,order,first,apply_ite Tag.name]
  simp only [Tag.name,Tag.present,
    ObjectProto.builtinTag,Id.run,pure,Cell.hasErrorData,Cell.regExpMatcher]
  erw [←string_test,←number_test,←boolean_test]
  rfl

theorem chosen {c : Cell} {a : Bool} {t : Tag} {before after : List Tag}
    (rank : order = before ++ t :: after)
    (earlier : ∀ b ∈ before, Tag.present c a b = false)
    (yes : Tag.present c a t = true) : ObjectProto.builtinTag c a = t.name := by
  rw [builtin,fallback,rank]
  clear rank
  induction before with
  | nil => simp [first,yes]
  | cons x xs ih =>
    simp only [List.cons_append,first,earlier x (.head _),Bool.false_eq_true,ite_false]
    exact ih (fun b mem => earlier b (List.mem_cons_of_mem _ mem))

theorem otherwise {c : Cell} {a : Bool}
    (absent : ∀ b ∈ order, Tag.present c a b = false) :
    ObjectProto.builtinTag c a = lit "Object" := by
  rw [builtin,fallback]
  generalize order = xs at *
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [first,absent x (.head _),Bool.false_eq_true,ite_false]
    exact ih (fun b mem => absent b (List.mem_cons_of_mem _ mem))

end Ecma262.Runtime.ObjectPrototype
