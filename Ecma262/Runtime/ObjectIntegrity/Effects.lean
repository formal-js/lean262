module

public import Ecma262.Runtime.ArrayMoves.Effects
public import Ecma262.Runtime.ObjectBuiltins

@[expose] public section

namespace Ecma262.Runtime.ObjectIntegrity
open ReferenceRecords OperatorsAudit
open ArrayMoves (check_eq)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {o : ObjectId} {level : Level} {v : Value}

def lock : Descriptor := { configurable := some false }

def descriptor (level : Level) (p : Property) : Descriptor :=
  match level,p.fields with
  | .frozen,.data .. => { lock with fields := .data none (some false) }
  | _,_ => lock

def fixed (level : Level) (p : Property) : Bool :=
  !p.configurable && match level,p.fields with
    | .frozen,.data _ w => !w
    | _,_ => true

/-- Sealing directly issues DefineOwnProperty on every key. Freezing
first inspects the current descriptor and skips an absent property. -/
def adjust (δ : Dispatch) (o : ObjectId) (level : Level) (k : Key) : Effect Unit :=
  match level with
  | .sealed => ArrayMoves.update δ o (.defineOwn k lock)
  | .frozen => followed (method δ o (.own k)) fun current =>
      match current with
      | none => success ()
      | some p => ArrayMoves.update δ o (.defineOwn k (descriptor .frozen p))

def change (δ : Dispatch) (o : ObjectId) (level : Level) (k : Key) : Effect Bool :=
  followed (adjust δ o level k) fun _ => success true

def inspect (δ : Dispatch) (o : ObjectId) (level : Level) (k : Key) : Effect Bool :=
  followed (method δ o (.own k)) fun current => success (current.all (fixed level))

def walk (visit : Key → Effect Bool) : List Key → Effect Bool
  | [] => success true
  | k::ks => followed (visit k) fun ok => if ok then walk visit ks else success false

def setLevel (δ : Dispatch) (o : ObjectId) (level : Level) : Effect Bool :=
  followed (method δ o .prevent) fun ok =>
    if ok then followed (method δ o .ownKeys) (walk (change δ o level)) else success false

def testLevel (δ : Dispatch) (o : ObjectId) (level : Level) : Effect Bool :=
  followed (method δ o .extensible) fun yes =>
    if yes then success false else followed (method δ o .ownKeys) (walk (inspect δ o level))

theorem run_set : run δ (setIntegrityLevel o level) = setLevel δ o level := by
  simp only [setIntegrityLevel,setLevel,Bind.bind,pure]
  rw [run_bind,run_invoke]
  congr 1
  funext ok
  cases ok
  · exact run_done _
  simp only [ite_true]
  rw [run_bind,run_invoke]
  congr 1
  funext ks
  induction ks with
  | nil => rw [walk]; exact run_done _
  | cons k ks ih =>
    simp only [List.forIn_cons,Bind.bind,Program.bind_assoc,walk,change,followed_assoc,followed_success,
      ite_true]
    cases level with
    | sealed =>
      simp only [adjust,definePropertyOrThrow,Program.bind_assoc]
      rw [run_bind,check_eq]
      exact congrArg (fun f => followed (ArrayMoves.update δ o (.defineOwn k lock)) (fun _ => f)) ih
    | frozen =>
      simp only [adjust,Program.bind_assoc,followed_assoc]
      rw [run_bind,run_invoke]
      congr 1
      funext current
      cases current with
      | none => rw [followed_success]; exact ih
      | some p =>
        simp only [definePropertyOrThrow,Program.bind_assoc]
        rw [run_bind,check_eq]
        cases fields : p.fields <;> simp only [descriptor,fields] <;> congr 1 <;>
          funext u <;> exact ih

theorem run_test : run δ (testIntegrityLevel o level) = testLevel δ o level := by
  simp only [testIntegrityLevel,testLevel,isExtensible,Bind.bind,pure]
  rw [run_bind,run_invoke]
  congr 1
  funext yes
  cases yes
  case true => exact run_done _
  simp only [Bool.false_eq_true,ite_false]
  rw [run_bind,run_invoke]
  congr 1
  funext ks
  induction ks with
  | nil => rw [walk]; exact run_done _
  | cons k ks ih =>
    simp only [List.forIn_cons,Bind.bind,Program.bind_assoc,walk,inspect,followed_assoc,followed_success]
    rw [run_bind,run_invoke]
    congr 1
    funext current
    cases current with
    | none => exact ih
    | some p =>
      obtain ⟨f,en,cfg⟩ := p
      cases cfg
      case true => exact run_done _
      cases level with
      | sealed => cases f <;> exact ih
      | frozen =>
        cases f with
        | accessor => exact ih
        | data v w =>
          cases w
          · exact ih
          · exact run_done _

end Ecma262.Runtime.ObjectIntegrity
