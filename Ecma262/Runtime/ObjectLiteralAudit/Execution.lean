module

public import Ecma262.Runtime.DestructuringAudit.Object
public import Ecma262.Runtime.LiteralObjects

@[expose] public section

namespace Ecma262.Runtime.ObjectLiteralAudit
open LiteralObjects ReferenceRecords
open ArgumentAudit (followed_assoc followed_done)
open DestructuringAudit (define run_define copy run_copy)

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {json : Bool}
    {h final : Heap} {out : Outcome Unit}

abbrev Named := (Key ⊕ PrivateName) → Program Value

def value (δ : Dispatch) (r : Realm) (expr : Evaluation) (named : Option Named)
    (setter : Bool) (k : Key) : Effect Value :=
  match named with
  | some make => if setter then evaluateValue δ r expr else run δ (make (.inl k))
  | none => evaluateValue δ r expr

def setPrototype (δ : Dispatch) (obj : ObjectId) (p : Option ObjectId) : Effect Unit :=
  followed (method δ obj (.setProto p)) fun _ => success ()

def install (δ : Dispatch) (obj : ObjectId) (setter : Bool) (k : Key) (v : Value) :
    Effect Unit :=
  if setter then
    match v with
    | .object p => setPrototype δ obj (some p)
    | .null => setPrototype δ obj none
    | _ => success ()
  else define δ obj k v

/-- Key evaluation precedes both named evaluation and GetValue. The
setter decision controls both name inference and property installation. -/
def pair (δ : Dispatch) (r : Realm) (obj : ObjectId) (json : Bool) (name : LiteralName)
    (expr : Evaluation) (named : Option Named) : Effect Unit :=
  followed (run δ name.eval) fun k =>
    let setter := !json && !name.computed && k == key "__proto__"
    followed (value δ r expr named setter k) (install δ obj setter k)

theorem run_computed (expr : Evaluation) :
    run δ (computedName r expr).eval = followed (evaluateValue δ r expr) (convert δ r) := by
  simp only [computedName,Bind.bind,run_bind,run_eval]
  congr 1
  funext v
  cases v <;> first | rfl | exact run_done _

theorem run_pair (name : LiteralName) (expr : Evaluation) (named : Option Named) :
    run δ (definePair r obj name expr named json) = pair δ r obj json name expr named := by
  simp only [definePair,protoSetter,pair,Bind.bind,run_bind]
  congr 1
  funext k
  cases named <;> by_cases test : (!json && !name.computed && k == key "__proto__") = true
  all_goals
    try simp only [Bool.not_eq_true] at test
    simp only [test,ite_true,Bool.false_eq_true,ite_false,value,run_bind,run_eval]
    congr 1
    funext v
  all_goals cases v <;> simp only [install,ite_true,Bool.false_eq_true,ite_false,setPrototype,
      pure,run_bind,run_define,run_done,run_invoke]


def one (δ : Dispatch) (r : Realm) (obj : ObjectId) (json : Bool) :
    LiteralDefinition → Effect Unit
  | .oversizedShorthand _ => unavailable
  | .shorthand name expr => followed (evaluateValue δ r expr) (define δ obj (.str name))
  | .spread expr => followed (evaluateValue δ r expr) fun v => copy δ r obj v []
  | .pair name expr named => pair δ r obj json name expr named
  | .method define => run δ (define obj)

def entries (δ : Dispatch) (r : Realm) (obj : ObjectId) (json : Bool) :
    List LiteralDefinition → Effect Unit
  | [] => success ()
  | item :: more => followed (one δ r obj json item) fun _ => entries δ r obj json more

theorem run_entries (items : List LiteralDefinition) :
    run δ (propertyDefinitionEvaluation r obj items json) = entries δ r obj json items := by
  induction items with
  | nil => exact run_done _
  | cons item rest ih =>
    unfold propertyDefinitionEvaluation at *
    rw [List.forIn_cons]
    simp only [Bind.bind,pure,run_bind,run_done] at ih
    cases item <;>
      simp only [entries,one,Bind.bind,pure,Program.bind_assoc,run_bind,run_eval,run_pair,run_copy,
        run_define,run_done,run_missing,followed_assoc,followed_success,ih]

def initial (r : Realm) : Cell := ordinaryWithSlots (some r.objectProto) []

def execution (δ : Dispatch) (r : Realm) (items : List LiteralDefinition) (json : Bool) :
    Effect Value :=
  followed (allocate (initial r)) fun obj =>
    followed (entries δ r obj json items) fun _ => success (.object obj)

theorem run_objectLiteral (items : List LiteralDefinition) :
    run δ (objectLiteral r items json) = execution δ r items json := by
  simp only [objectLiteral,ordinaryObjectCreate,ordinaryObjectCreateWithSlots,Bind.bind,pure,
    run_bind,run_done,run_entries,run_alloc,execution,initial]


theorem append (xs ys : List LiteralDefinition) :
    entries δ r obj json (xs ++ ys) =
      followed (entries δ r obj json xs) fun _ => entries δ r obj json ys := by
  induction xs with
  | nil => simp [entries,followed_success]
  | cons first rest ih => simp only [List.cons_append,entries,ih,followed_assoc]

/-- The recursive PropertyDefinitionList step is equivalent to evaluating
the prefix first. No later definition can occur on the abrupt branch. -/
theorem last (xs : List LiteralDefinition) (item : LiteralDefinition) :
    Runs δ h (propertyDefinitionEvaluation r obj (xs ++ [item]) json) final out ↔
      (∃ mid, entries δ r obj json xs h mid (.ok ()) ∧ one δ r obj json item mid final out) ∨
      ∃ err, entries δ r obj json xs h final (.error err) ∧ out = .error err := by
  change run δ _ _ _ _ ↔ _
  rw [run_entries,append]
  have single : entries δ r obj json [item] = one δ r obj json item := followed_done _
  rw [single]
  simp [followed]
  grind

theorem object_iff (items : List LiteralDefinition) :
    Runs δ h (objectLiteral r items json) final answer ↔
      ∃ obj, h.objects obj = none ∧
        ((entries δ r obj json items (h.set obj (initial r)) final (.ok ()) ∧
          answer = .ok (.object obj)) ∨
          ∃ err, entries δ r obj json items (h.set obj (initial r)) final (.error err) ∧
            answer = .error err) := by
  change run δ _ _ _ _ ↔ _
  rw [run_objectLiteral]
  simp only [execution,followed,allocate,success]
  grind

/-- Computed spellings and all colon names in a ParseJSON evaluation
are ordinary data definitions, even when they spell "__proto__". -/
theorem data_pair (name : LiteralName) (expr : Evaluation) (named : Option Named)
    (plain : json = true ∨ name.computed = true) :
    run δ (definePair r obj name expr named json) =
      followed (run δ name.eval) fun k =>
        followed (match named with
          | some make => run δ (make (.inl k))
          | none => evaluateValue δ r expr) (define δ obj k) := by
  rw [run_pair]
  rcases plain with h|h <;> cases named <;> simp [pair,h,value] <;> rfl

theorem literal_proto (expr : Evaluation) (named : Option Named) :
    run δ (definePair r obj (textName (lit "__proto__")) expr named false) =
      followed (evaluateValue δ r expr) (install δ obj true (key "__proto__")) := by
  rw [run_pair]
  simp only [pair,textName,run_done,followed_success]
  cases named <;> rfl

end Ecma262.Runtime.ObjectLiteralAudit
