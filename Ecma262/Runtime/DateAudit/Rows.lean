module

public import Ecma262.Runtime.DateAudit.Methods
public import Ecma262.Runtime.RealmStages.Steps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DateAudit
open RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Source where
  | direct (v : Value)
  | function (name : JSString) (n : Nat) (code : Builtin)

def Source.make (r : Realm) : Source → Program Value
  | .direct v => .done v
  | .function name n code => do
    return .object (← createBuiltinFunction r code n (.str name))

structure Row where
  name : Option JSString
  source : Source
  writable : Bool := true
  configurable : Bool := true
  aliasGMT : Bool := false

def gmt := lit "toGMTString"

def toKey (r : Realm) : Option JSString → Key
  | some text => .str text
  | none => .sym r.options.toPrimitiveSymbol

def Row.names (x : Row) : List (Option JSString) :=
  x.name :: if x.aliasGMT then [some gmt] else []

def Row.keys (r : Realm) (x : Row) := x.names.map (toKey r)

def Row.put (r : Realm) (o : ObjectId) (x : Row) (v : Value) : Program Unit := do
  installData o (toKey r x.name) v x.writable x.configurable
  if x.aliasGMT then installData o (key "toGMTString") v

def rowsProgram (r : Realm) (o : ObjectId) : List Row → Program Unit
  | [] => .done ()
  | x :: xs => Program.bind (x.source.make r) fun v =>
    Program.bind (x.put r o v) (fun _ => rowsProgram r o xs)

def ctorRows (r : Realm) : List Row :=
  [{name := some (lit "now"),source := .function (lit "now") 0 .dateNow},
   {name := some (lit "parse"),source := .function (lit "parse") 1 .dateParse},
   {name := some (lit "prototype"),source := .direct (.object r.dateProto),
     writable := false,configurable := false},
   {name := some (lit "UTC"),source := .function (lit "UTC") 7 .dateUTC}]

def backlink (r : Realm) : Row :=
  {name := some (lit "constructor"),source := .direct (.object r.dateConstructor)}

def dateRow (alias : Bool) (entry : JSString × Nat × DateMethod) : Row :=
  {name := some entry.1,source := .function entry.1 entry.2.1 (.date entry.2.2),
   aliasGMT := alias && entry.2.2 == .toUTCString}

def methodRow (code : α → Builtin) (entry : JSString × Nat × α) : Row :=
  {name := some entry.1,source := .function entry.1 entry.2.1 (code entry.2.2)}

def symbol : Row :=
  {name := none,source := .function (lit "[Symbol.toPrimitive]") 1 (.date .toPrimitive),
   writable := false}

def extension (getter setter : Bool) :=
  legacyDateMethods.filter fun (_,_,op) => if op == .getYear then getter else setter

def rows (r : Realm) (alias getter setter : Bool) :=
  [backlink r] ++ dateMethods.map (dateRow alias) ++
  LocaleFormat.dateMethods.map (methodRow .localeFormat) ++
  (localDateMethods ++ extension getter setter).map (methodRow .localDate) ++ [symbol]

def keys (r : Realm) (xs : List Row) := xs.flatMap (Row.keys r)

private theorem distinct (r : Realm) (xs : List Row) (h : (xs.flatMap Row.names).Nodup) :
    (keys r xs).Nodup := by
  have inj : Function.Injective (toKey r) := by
    intro a b eq
    cases a <;> cases b <;> simp [toKey] at *
    exact eq
  rw [show keys r xs = (xs.flatMap Row.names).map (toKey r) by
    simp only [keys,List.map_flatMap]; rfl]
  exact List.Pairwise.map _ (fun _ _ ne eq => ne (inj eq)) h

theorem distinct_rows (r : Realm) (alias getter setter : Bool) :
    (keys r (rows r alias getter setter)).Nodup := by
  apply distinct
  change ((rows r alias getter setter).flatMap Row.names).Nodup
  simp only [rows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    show (backlink r).names = [some (lit "constructor")] by rfl]
  cases alias <;> cases getter <;> cases setter <;> decide +kernel

theorem ctor_keys (r : Realm) :
    keys r (ctorRows r) = [key "now",key "parse",key "prototype",key "UTC"] := rfl

private theorem append (r : Realm) (o : ObjectId) (xs ys : List Row) :
    rowsProgram r o (xs ++ ys) =
      Program.bind (rowsProgram r o xs) (fun _ => rowsProgram r o ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,rowsProgram,Program.bind_assoc,ih]

private theorem methods (r : Realm) (o : ObjectId) (f : α → Builtin)
    (xs : List (JSString × Nat × α)) :
    rowsProgram r o (xs.map (methodRow f)) =
      (do for (name,n,op) in xs do installMethods r o [(name,n,f op)]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,n,op⟩ := x
    simp only [List.map_cons,rowsProgram,ih,Row.put,methodRow,Source.make,
      installMethods,List.forIn_cons,List.forIn_nil,bind_eq,Program.bind_assoc,
      pure_eq,Bool.false_eq_true,ite_false]
    rfl

private theorem dates (r : Realm) (o : ObjectId) (alias : Bool)
    (xs : List (JSString × Nat × DateMethod)) :
    rowsProgram r o (xs.map (dateRow alias)) =
      (do for (name,n,op) in xs do
        let f ← createBuiltinFunction r (.date op) n (.str name)
        installData o (.str name) (.object f)
        if alias && op == .toUTCString then installData o (key "toGMTString") (.object f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,n,op⟩ := x
    simp only [List.map_cons,rowsProgram,ih,Row.put,dateRow,Source.make,List.forIn_cons,
      bind_eq,Program.bind_assoc,pure_eq]
    split
    · simp only [Program.bind_assoc,pure_eq]; rfl
    · rfl

def prototype (r : Realm) : Cell := {base := Ordinary.create (some r.objectProto)}

theorem installer (r : Realm) (legacy : Bool) (extra : LegacyBuiltins) :
    installDate r legacy extra = (do
      installFunction r r.dateConstructor .dateCtor r.functionProto 7 (lit "Date")
      Program.issue (.newIntrinsic r.dateProto (prototype r))
      rowsProgram r r.dateConstructor (ctorRows r)
      rowsProgram r r.dateProto (rows r (legacy || extra.toGMTString)
        (legacy || extra.getYear) (legacy || extra.setYear))) := by
  have selected :
      (legacyDateMethods.filter fun (_,_,op) =>
        legacy || (if op == .getYear then extra.getYear else extra.setYear)) =
      extension (legacy || extra.getYear) (legacy || extra.setYear) := by
    cases legacy <;> rfl
  simp only [installDate,selected,rows,append,dates,methods,ctorRows,rowsProgram,
    backlink,symbol,Row.put,Source.make,installMethods,List.forIn_cons,List.forIn_nil,
    bind_eq,Program.bind_assoc,pure_eq,done_eq,end_eq,Bool.false_eq_true,ite_false]
  rfl

end Ecma262.Runtime.DateAudit
