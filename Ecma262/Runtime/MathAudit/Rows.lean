module

public import Ecma262.Runtime.RealmStages.Steps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MathAudit
open RealmStages StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Row where
  | constant (name : JSString) (n : Number)
  | tag
  | method (name : JSString) (len : Nat) (op : Builtin)

def Row.name : Row → Option JSString
  | .constant s _ | .method s .. => some s
  | .tag => none

def toKey (r : Realm) : Option JSString → Key
  | some s => .str s
  | none => .sym r.tagSymbol

def Row.key (r : Realm) (x : Row) := toKey r x.name

def Row.step (r : Realm) : Row → Step
  | .constant s n => .put r.mathObject (.str s) (.number n) false false
  | .tag => .put r.mathObject (.sym r.tagSymbol) (.string (lit "Math")) false true
  | .method s n op => .method r.mathObject (.str s) s n op

def constRow (x : JSString × Number) := Row.constant x.1 x.2
def opRow (x : JSString × Nat × MathMethod) := Row.method x.1 x.2.1 (.math x.2.2)
def randomRow := Row.method (lit "random") 0 .mathRandom

def rows : List Row :=
  mathConstants.map constRow ++ [.tag] ++ mathMethodsBeforeRandom.map opRow ++
    [randomRow] ++ mathMethodsAfterRandom.map opRow

theorem distinct (r : Realm) : (rows.map (Row.key r)).Nodup := by
  have names : (rows.map Row.name).Nodup := by decide +kernel
  have inj : Function.Injective (toKey r) := by
    intro a b h
    cases a <;> cases b <;> simp [toKey] at *
    exact h
  rw [show Row.key r = toKey r ∘ Row.name from rfl,← List.map_map]
  exact List.Pairwise.map _ (fun _ _ ne eq => ne (inj eq)) names

private theorem constants (r : Realm) (xs : List (JSString × Number)) :
    execute r ((xs.map constRow).map (Row.step r)) =
    (do for (s,n) in xs do installData r.mathObject (.str s) (.number n) false false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,n⟩ := x
    simp only [List.map_cons,execute,ih,List.forIn_cons,bind_eq,Program.bind_assoc,pure_eq]
    rfl

private theorem operations (r : Realm) (xs : List (JSString × Nat × MathMethod)) :
    execute r ((xs.map opRow).map (Row.step r)) =
    (do for (s,n,op) in xs do installMethods r r.mathObject [(s,n,.math op)]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,n,op⟩ := x
    simp only [List.map_cons,execute,ih,List.forIn_cons,bind_eq,Program.bind_assoc,pure_eq]
    have eq := execute_table r r.mathObject [(s,n,.math op)]
    rw [← eq]
    simp only [table,List.map_cons,List.map_nil,execute,end_eq]
    rfl

def mathCell (r : Realm) : Cell := {base := Ordinary.create (some r.objectProto)}

theorem installer (r : Realm) : installMath r =
    Program.bind (Program.issue (.newIntrinsic r.mathObject (mathCell r)))
      (fun _ => execute r (rows.map (Row.step r))) := by
  have rand := execute_table r r.mathObject [(lit "random",0,.mathRandom)]
  simp only [table,List.map_cons,List.map_nil,execute,end_eq] at rand
  simp only [installMath,rows,List.map_append,execute_append,constants,operations,List.map_cons,
    List.map_nil,execute,end_eq,randomRow,Row.step,rand,bind_eq,Program.bind_assoc]
  rfl

end Ecma262.Runtime.MathAudit
