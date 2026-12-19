module

public import Ecma262.Runtime.Tail.Resources.ScriptBranchCode

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
open Branch (keyF keyX count Next Compiled)
open Lexical (Room atStack)
open EnvironmentRecords (store at_store Container)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {t : OrdinaryFunctionSyntax} {h : Heap} {n k i : Nat} {host : Host}
  {policy : Option Sort.Policy} {δ : Dispatch}
local notation "machine" => ecmaDispatch r {} host policy

def emptyGlobal (r : Realm) := GlobalEnv.create r.globalObject r.globalObject

def put (g : GlobalEnv) (name : JSString) (v : Option Value) : GlobalEnv :=
  {g with declarative := g.declarative.put name (some ⟨.immutableBinding true,v⟩)}

def pendingX (r : Realm) := put (emptyGlobal r) keyX none
def givenX (r : Realm) (n : Nat) := put (pendingX r) keyX (some (count n))
def pendingF (r : Realm) (n : Nat) := put (givenX r n) keyF none
def linked (r : Realm) (n : Nat) (fn : ObjectId) := put (pendingF r n) keyF (some (.object fn))

def global (h : Heap) (r : Realm) (g : GlobalEnv) := store h r.globalEnv (.global g)

def given (h : Heap) (r : Realm) (n : Nat) :=
  global (global h r (pendingX r)) r (givenX r n)

def supply (r : Realm) (n : Nat) : Program Unit := do
  createBinding r.globalEnv keyX (.immutableBinding true)
  initializeBinding r.globalEnv keyX (count n)

def entered (h : Heap) (r : Realm) (i : Nat) :=
  atStack h (scriptContext r i :: h.contexts)
def reserved (h : Heap) (r : Realm) (i n : Nat) :=
  global (entered h r i) r (pendingF r n)
def installed (h : Heap) (r : Realm) (i n : Nat) (t : OrdinaryFunctionSyntax) (fn : ObjectId) :=
  ArrowAudit.installed (reserved h r i n) (scriptContext r i) r.globalEnv t fn keyF
def closed (h : Heap) (r : Realm) (i n : Nat) (t : OrdinaryFunctionSyntax) (fn : ObjectId) :=
  global (installed h r i n t fn) r (linked r n fn)
def slots (h : Heap) (r : Realm) (i n : Nat) (t : OrdinaryFunctionSyntax) :=
  function r t i (reserved h r i n)

theorem supply_run (blank : h.envs r.globalEnv = some (.global (emptyGlobal r))) (n : Nat) :
    Runs δ h (supply r n) (given h r n) (.ok ()) := by
  have create : Runs δ h (createBinding r.globalEnv keyX (.immutableBinding true))
      (global h r (pendingX r)) (.ok ()) :=
    (Container.create_iff (c := .global (emptyGlobal r))
      (d := (emptyGlobal r).declarative) blank trivial rfl).mpr ⟨rfl,rfl⟩
  exact create.bind_normal ((Container.initialize_iff (c := .global (pendingX r))
      (d := (pendingX r).declarative) (k := .immutableBinding true)
      at_store trivial rfl).mpr ⟨rfl,rfl⟩)

/-- Abstract over all other own properties of the ordinary global object. -/
def OpenName (r : Realm) (h : Heap) :=
  ∃ c, h.objects r.globalObject = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.own (.str keyF) = none

theorem instantiate (blank : h.envs r.globalEnv = some (.global (givenX r n)))
    (openName : OpenName r h) (t : OrdinaryFunctionSyntax) (i : Nat) :
    Runs machine (entered h r i)
      (globalDeclarationInstantiation r.globalEnv (program t).lexical
        ((program t).variables.map IR.VarDecl.denote) (program t).legacySites) (reserved h r i n) (.ok ()) := by
  obtain ⟨c,obj,ordinary,untyped,absent⟩ := openName
  have current : (entered h r i).envs r.globalEnv = some (.global (givenX r n)) := blank
  have see : (entered h r i).objects r.globalObject = some c := obj
  have prop : Runs machine (entered h r i) (invoke r.globalObject (.own (.str keyF)))
      (entered h r i) (.ok none) := by
    rw [←absent]
    refine .step (.invoke see (body := .done (c.base.own (.str keyF))) ?_ .done) .done
    simp only [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,untyped]
    rfl
  have read : Runs machine (entered h r i) (globalRecord r.globalEnv)
      (entered h r i) (.ok (givenX r n)) := .step (.readEnv current) .done
  have restricted : Runs machine (entered h r i) (hasRestrictedGlobalProperty (givenX r n) keyF)
      (entered h r i) (.ok false) := prop.bind_normal .done
  have check : Runs machine (entered h r i)
      (GlobalAudit.checkLexical r.globalEnv ⟨keyF,true⟩) (entered h r i) (.ok ()) :=
    read.bind_normal (restricted.bind_normal .done)
  have create : Runs machine (entered h r i) (createBinding r.globalEnv keyF (.immutableBinding true))
      (reserved h r i n) (.ok ()) :=
    (Container.create_iff (c := .global (givenX r n))
      (d := (givenX r n).declarative) current trivial rfl).mpr ⟨rfl,rfl⟩
  rw [GlobalAudit.exact_program]
  exact GlobalAudit.success_iff.mpr (.cons check (.cons .done (.cons create .nil)))

theorem close {fn : ObjectId} (fresh : h.objects fn = none) (i n : Nat)
    (t : OrdinaryFunctionSyntax) :
    Runs machine (reserved h r i n) ((declaration t).run r)
      (closed h r i n t fn) (.ok (.normal none)) := by
  let ctx := scriptContext r i
  have record : (reserved h r i n).envs r.globalEnv = some (.global (pendingF r n)) := at_store
  have resolve : Runs machine (reserved h r i n) (resolveBinding keyF true) (reserved h r i n)
      (.ok ⟨.binding r.globalEnv keyF,true⟩) :=
    EnvironmentRecords.resolve_iff.mpr ⟨ctx,r.globalEnv,rfl,rfl,.found record .done⟩
  have arrow : Runs machine (reserved h r i n) (AssignmentRhs.evaluate r (some keyF)
      ((ScriptSyntax.arrowExpression t).rhs r)) (installed h r i n t fn) (.ok (.object fn)) :=
    (ArrowAudit.inference t r keyF).mpr ⟨fn,⟨ctx,r.globalEnv,keyF,rfl,rfl,fresh,rfl,rfl⟩,rfl⟩
  have init : Runs machine (installed h r i n t fn) (initializeBinding r.globalEnv keyF (.object fn))
      (closed h r i n t fn) (.ok ()) :=
    (Container.initialize_iff (c := .global (pendingF r n)) (d := (pendingF r n).declarative)
      (k := .immutableBinding true) (h := installed h r i n t fn) (i := r.globalEnv) (n := keyF)
      (v := .object fn) at_store trivial rfl).mpr ⟨rfl,rfl⟩
  simp only [declaration,ScriptBody.run,IR.Stmt.denote,IR.Dispose.denoteOpt,IR.Binding.denoteAll,
    IR.Binding.denote,lexicalDeclaration,bindingEvaluation,List.forIn_cons,
    List.forIn_nil,Bind.bind,Program.bind_assoc]
  exact resolve.bind_normal (arrow.bind_normal (init.bind_normal .done))

end Ecma262.Runtime.Tail.Resources.ScriptBranch
