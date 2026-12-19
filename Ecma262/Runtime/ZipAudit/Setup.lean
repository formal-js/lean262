module

public import Ecma262.Runtime.ZipAudit.Close

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ZipAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {obj : ObjectId} {its : List IteratorRecord} {keys : List Key}

/-- Reject all non-string option values without ToPrimitive hooks. The
padding getter is reached only via the exact string "longest". -/
def readMode (obj : ObjectId) : Value → Program (ZipMode × Option ObjectId)
  | .undefined => .done (.shortest,none)
  | .string s =>
    if s = lit "shortest" then .done (.shortest,none)
    else if s = lit "strict" then .done (.strict,none)
    else if s = lit "longest" then do
      match ← get obj (key "padding") with
      | .undefined => return (ZipMode.longest,none)
      | .object p => return (ZipMode.longest,some p)
      | _ => .raise .typeError
    else .raise .typeError
  | _ => .raise .typeError

private theorem mode (v : Value) :
    Program.bind (validateStringOption r v .reject (some [lit "shortest",lit "longest",lit "strict"])
      (.string (lit "shortest"))) (fun
      | some s => do
        if s = lit "shortest" then return (.shortest,none)
        if s = lit "strict" then return (.strict,none)
        let pad ← get obj (key "padding")
        if pad = .undefined then return (ZipMode.longest,none)
        return (ZipMode.longest,some (← requireObject pad))
      | _ => required none) = readMode obj v := by
  cases v <;> try rfl
  rename_i s
  by_cases a : s = lit "shortest"
  · subst s; rfl
  by_cases b : s = lit "strict"
  · subst s; rfl
  by_cases c : s = lit "longest"
  · subst s
    change Program.bind (get obj (key "padding")) (fun pad => do
        if pad = .undefined then return (ZipMode.longest,none)
        return (ZipMode.longest,some (← requireObject pad))) =
      Program.bind (get obj (key "padding")) (fun
        | .undefined => .done (ZipMode.longest,none)
        | .object p => .done (ZipMode.longest,some p)
        | _ => .raise .typeError)
    congr 1; funext pad; cases pad <;> rfl
  · have reject : [lit "shortest",lit "longest",lit "strict"].contains s = false := by
      simp [a,b,c]
    simp only [readMode,a,b,c,ite_false]
    change Program.bind (Program.bind (Program.done s) (fun x =>
        if [lit "shortest",lit "longest",lit "strict"].contains x then
          Program.done (some x) else Program.raise .typeError)) _ = _
    simp only [Program.done,Program.bind,reject]
    rfl

theorem options (r : Realm) (v : Value) :
    Zip.options r v = Program.bind (getOptionsObject v) (fun o =>
      Program.bind (get o (key "mode")) (readMode o)) := by
  simp only [Zip.options,getStringOption,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  congr 1
  funext o
  congr 1
  funext value
  exact mode (r := r) (obj := o) value

/-- Descriptors are re-read at the time each key is reached. Undefined
values skip flattening and do not add a key to the padding pass. -/
def select (r : Realm) (o : ObjectId) (selected : List Key) (openIters : List IteratorRecord) :
    List Key → Program (List Key × List IteratorRecord)
  | [] => .done (selected,openIters)
  | k :: rest => do
    let desc ← ifAbruptCloseIterators r openIters (invoke o (.own k))
    if desc.any Property.enumerable then
      let item ← ifAbruptCloseIterators r openIters (get o k)
      if item = .undefined then select r o selected openIters rest
      else
        let it ← ifAbruptCloseIterators r openIters (getIteratorFlattenable r item false)
        select r o (selected ++ [k]) (openIters ++ [it]) rest
    else select r o selected openIters rest

private def keyLoop (r : Realm) (obj : ObjectId) (keys : List Key) (its : List IteratorRecord)
    (all : List Key) : Program (List Key × List IteratorRecord) := do
  let mut keys := keys
  let mut its := its
  for k in all do
    let prop ← ifAbruptCloseIterators r its (invoke obj (.own k))
    if prop.any Property.enumerable then
      let value ← ifAbruptCloseIterators r its (get obj k)
      unless value = .undefined do
        let it ← ifAbruptCloseIterators r its (getIteratorFlattenable r value false)
        keys := keys ++ [k]
        its := its ++ [it]
  return (keys,its)

private theorem keyLoop_eq (ks : List Key) : keyLoop r obj keys its ks = select r obj keys its ks := by
  induction ks generalizing keys its with
  | nil => rfl
  | cons k ks ih =>
    simp only [keyLoop,List.forIn_cons,select,
      show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    congr 1
    funext desc
    split
    · rw [Program.bind_assoc]
      congr 1
      funext item
      split
      · exact ih
      · rw [Program.bind_assoc]; congr 1; funext it; exact ih
    · exact ih

theorem keyed (r : Realm) (obj : ObjectId) :
    Zip.keyedInputs r obj = Program.bind (invoke obj .ownKeys) (select r obj [] []) := by
  change Program.bind (invoke obj .ownKeys) (keyLoop r obj [] []) = _
  congr 1; funext all; exact keyLoop_eq all

end Ecma262.Runtime.ZipAudit
