module

public import Ecma262.Runtime.ProxyAudit.Descriptors
public import Ecma262.Runtime.ProxyAudit.Keys

@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Every effect visible to an outer proxy method. A nested invocation
is part of the corresponding operation, never an extra outer trap call.
The indices ensure the argument and result types agree at every step. -/
inductive Phase : Type → Type 1 where
  | lookup (r : Realm) (handler : ObjectId) (name : Key) : Phase (Option ObjectId)
  | forward (t : ObjectId) (m : Method α) : Phase α
  | arguments (r : Realm) (args : List Value) : Phase ObjectId
  | attributes (r : Realm) (d : Descriptor) : Phase Value
  | callback (a : Trap) (args : List Value) : Phase Value
  | descriptor (r : Realm) (obj : ObjectId) : Phase Descriptor
  | list (r : Realm) (value : Value) : Phase (List Key)
  | query (t : ObjectId) (m : Method α) : Phase α

abbrev Response := ∀ {α : Type}, Phase α → Effect α

def execute (δ : Dispatch) : Response
  | _, .lookup r h k => run δ (getMethod r (.object h) k)
  | _, .forward t m => method δ t m
  | _, .arguments r args => run δ (createArrayFromList r args)
  | _, .attributes r d => run δ (fromPropertyDescriptor r (some d))
  | _, .callback a args => handler δ a args
  | _, .descriptor r obj => run δ (toPropertyDescriptor r (.object obj))
  | _, .list r v => run δ (createListFromArrayLike r v asKey)
  | _, .query t m => method δ t m

/-- The order of the proxy algorithms independently of any implementation
of a lookup, callback, conversion or target operation. -/
inductive Order : Type → Type 1 where
  | ret (x : α) : Order α
  | reject : Order α
  | op (e : Phase α) : Order α
  | seq (e : Order β) (next : β → Order α) : Order α

def eval (act : Response) : Order α → Effect α
  | .ret v => success v
  | .reject => failure .typeError
  | .op e => act e
  | .seq prior next => followed (eval act prior) fun x => eval act (next x)

def guard (test : Prop) [Decidable test] (x : α) : Order α :=
  if test then .ret x else .reject

def conceal (t : ObjectId) (k : Key) : Order Unit :=
  .seq (.op (.query t (.own k))) fun old =>
    match old with
    | none => .ret ()
    | some p => if p.configurable then
        .seq (.op (.query t .extensible)) fun ext => guard (ext = true) ()
      else .reject

def stable (t : ObjectId) (proto : Option ObjectId) : Order Unit :=
  .seq (.op (.query t .extensible)) fun ext =>
    if ext then .ret ()
    else .seq (.op (.query t .getProto)) fun actual => guard (proto = actual) ()

def scan (t : ObjectId) : List Key → Order (List Key × List Key)
  | [] => .ret ([],[])
  | k :: ks =>
    .seq (.op (.query t (.own k))) fun prop =>
    .seq (scan t ks) fun rest => .ret (classify k prop rest)

def compare (t : ObjectId) (ks : List Key) : Order (List Key) :=
  .seq (.op (.query t .extensible)) fun ext =>
  .seq (.op (.query t .ownKeys)) fun keys =>
  .seq (scan t keys) fun parts => guard (Proxy.validKeys ext ks keys parts.1 = true) ks

/-- Only defineProperty, apply and construct prepare an argument object.
Every other branch passes the original values and keys directly. -/
def prepare (r : Realm) : Method α → Order (List Value)
  | .getProto | .extensible | .prevent | .ownKeys => .ret []
  | .setProto p => .ret [protoValue p]
  | .get k recv => .ret [keyValue k,recv]
  | .set k v recv => .ret [keyValue k,v,recv]
  | .has k | .own k | .delete k => .ret [keyValue k]
  | .defineOwn k d => .seq (.op (.attributes r d)) fun value => .ret [keyValue k,value]
  | .call recv args => .seq (.op (.arguments r args)) fun obj => .ret [recv,.object obj]
  | .construct args nt => .seq (.op (.arguments r args)) fun obj => .ret [.object obj,.object nt]
  | .protoCycle _ | .isArray => .reject

/-- Effects here take place after the trap has returned. In [[GetOwnProperty]]
the old descriptor and extensibility are sampled *before* conversion of
the reported object. [[OwnPropertyKeys]] converts to a list *first*. -/
def validate (a : Trap) (value : Value) : Method α → Order α
  | .getProto =>
    match value with
    | .null => .seq (stable a.target none) fun _ => .ret none
    | .object p => .seq (stable a.target (some p)) fun _ => .ret (some p)
    | _ => .reject
  | .setProto p =>
    if value.toBoolean a.r.options.web then .seq (stable a.target p) fun _ => .ret true else .ret false
  | .extensible =>
    .seq (.op (.query a.target .extensible)) fun ext => guard (ext = value.toBoolean a.r.options.web) ext
  | .prevent =>
    if value.toBoolean a.r.options.web then
      .seq (.op (.query a.target .extensible)) fun ext => guard (ext = false) true
    else .ret false
  | .own k =>
    match value with
    | .undefined => .seq (conceal a.target k) fun _ => .ret none
    | .object obj =>
      .seq (.op (.query a.target (.own k))) fun old =>
      .seq (.op (.query a.target .extensible)) fun ext =>
      .seq (.op (.descriptor a.r obj)) fun d =>
        guard (permits ext old (fullDescriptor d.complete) = true) (some d.complete)
    | _ => .reject
  | .defineOwn k d =>
    if value.toBoolean a.r.options.web then
      .seq (.op (.query a.target (.own k))) fun old =>
      .seq (.op (.query a.target .extensible)) fun ext =>
        guard (permits ext old d = true) true
    else .ret false
  | .get k _ =>
    .seq (.op (.query a.target (.own k))) fun old => guard (canRead value old) value
  | .set k v _ =>
    if value.toBoolean a.r.options.web then
      .seq (.op (.query a.target (.own k))) fun old => guard (canWrite v old) true
    else .ret false
  | .has k =>
    if value.toBoolean a.r.options.web then .ret true else .seq (conceal a.target k) fun _ => .ret false
  | .delete k =>
    if value.toBoolean a.r.options.web then .seq (conceal a.target k) fun _ => .ret true else .ret false
  | .ownKeys =>
    .seq (.op (.list a.r value)) fun ks =>
      if ks.Nodup then compare a.target ks else .reject
  | .call .. => .ret value
  | .construct .. =>
    match value with
    | .object obj => .ret obj
    | _ => .reject
  | .protoCycle _ | .isArray => .reject

def chosen (a : Trap) (m : Method α) : Order α :=
  .seq (prepare a.r m) fun args =>
  .seq (.op (.callback a args)) fun value => validate a value m

def order (r : Realm) (t u : ObjectId) (name : Key) (m : Method α) : Order α :=
  .seq (.op (.lookup r u name)) fun result =>
    match result with
    | none => .op (.forward t m)
    | some fn => chosen ⟨r,t,u,fn⟩ m
end Ecma262.Runtime.ProxyReentry
