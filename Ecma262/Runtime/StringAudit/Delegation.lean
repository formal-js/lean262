module

public import Ecma262.Runtime.StringAudit.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open ReferenceRecords
open PromiseAudit (Code entered active)
open PromiseAudit.States (active_normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

/-- The six String entry points with a user-selected symbol protocol. -/
inductive Protocol where
  | matcher (op : StringPatternMethod) | splitter | replacer (all : Bool)

namespace Protocol

def role : Protocol → Role
  | .matcher op => .pattern op
  | .splitter => .method .split
  | .replacer true => .method .replaceAll
  | .replacer false => .method .replace

def keyOf (r : Realm) : Protocol → SymbolId
  | .matcher op => symbol r op
  | .splitter => r.splitSymbol
  | .replacer _ => r.replaceSymbol

def checked : Protocol → Bool
  | .matcher .matchAll | .replacer true => true
  | _ => false

def argsFor (p : Protocol) (recv other : Value) :=
  match p with
  | .matcher _ => [recv]
  | _ => [recv,other]

variable {r caller : Realm} {δ : Dispatch} {h f mid start : Heap} {fn o : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv other : Value} {p : Protocol} {out : Outcome Value}

/-- A custom hook, including a throwing hook, ends the String operation.
No check of the type or iterator protocol of its return value occurs. -/
theorem delegated
    (valid : SubstitutionAudit.require recv h h (.ok ()))
    (guarded : if p.checked then SubstitutionAudit.global δ r o h mid (.ok ()) else mid = h)
    (found : hook δ o (p.keyOf r) mid start (.ok (some fn)))
    (called : dispatchCall δ (.object fn) (.object o) (p.argsFor recv other) start f out) :
    Runs δ h (p.role.program r recv [.object o,other]) f out := by
  cases p with
  | matcher op =>
    apply customPattern (op := op) (r := r) (obj := o) valid _ found called
    cases op <;> exact guarded
  | splitter =>
    have eq : mid = h := guarded
    subst mid
    exact customSplit valid found called
  | replacer all =>
    have replaced : SubstitutionAudit.lookup δ r recv other all o mid f out :=
      .inl ⟨start,some fn,found,called⟩
    have result : run δ (StringFn.replace r recv (.object o) other all) h f out := by
      rw [SubstitutionAudit.run_replace,SubstitutionAudit.algorithm]
      refine .inl ⟨h,(),valid,?_⟩
      cases all
      · have eq : mid = h := guarded
        exact eq ▸ replaced
      · exact .inl ⟨mid,(),guarded,replaced⟩
    cases all <;> exact result

local notation "dispatch" => ecmaDispatch caller opts host policy

/-- A concrete allowed override. The Error.isError builtin is a callable
object with writable symbol properties. It acts as its own hook. -/
def handler (r : Realm) (o : ObjectId) (sym : SymbolId) : Cell :=
  let c := StandardObjects.builtFunction r .errorIsError r.functionProto 1 (lit "isError") (lit "isError")
  let b := c.base.put (.sym r.matchSymbol) ⟨.data (.boolean false) true,true,true⟩
  {c with base := b.put (.sym sym) ⟨.data (.object o) true,true,true⟩}

private theorem data {sym k : SymbolId} {v : Value}
    (live : h.objects o = some (handler r o sym))
    (prop : (handler r o sym).base.own (.sym k) = some ⟨.data v true,true,true⟩) :
    method dispatch o (.get (.sym k) (.object o)) h h (.ok v) := by
  refine ⟨_,ordinaryGet o (.sym k) (.object o),live,rfl,?_⟩
  refine .step (response := .ok (some ⟨.data v true,true,true⟩)) (h' := h)
    (.invoke live (body := .done (some ⟨.data v true,true,true⟩)) ?_ .done) .done
  change some (Program.done ((handler r o sym).base.own (.sym k))) = _
  rw [prop]

private theorem self {sym : SymbolId} (live : h.objects o = some (handler r o sym)) :
    hook dispatch o sym h h (.ok (some o)) := by
  have own : (handler r o sym).base.own (.sym sym) = some ⟨.data (.object o) true,true,true⟩ := by
    simp only [handler,Ordinary.put,ite_true]
  exact .inl ⟨h,.object o,data live own,.inl ⟨h,_,⟨_,live,rfl,rfl⟩,rfl,rfl⟩⟩

private theorem not_regex {sym : SymbolId} (live : h.objects o = some (handler r o sym))
    (distinct : r.matchSymbol ≠ sym) : SubstitutionAudit.global dispatch r o h h (.ok ()) := by
  have own : (handler r o sym).base.own (.sym r.matchSymbol) =
      some ⟨.data (.boolean false) true,true,true⟩ := by
    simp only [handler,Ordinary.put,Key.sym.injEq,distinct,ite_false,ite_true]
  exact .inl ⟨h,false,.inl ⟨h,.boolean false,data live own,rfl,rfl⟩,rfl,rfl⟩

private theorem hook_result {sym : SymbolId} (live : h.objects o = some (handler r o sym))
    (receiver : SymbolId) (rest : List Value) :
    dispatchCall dispatch (.object o) (.object o) (.symbol receiver :: rest) h h (.ok (.boolean false)) := by
  rw [←run_call]
  have code : Code r h o .errorIsError := ⟨_,live,rfl,rfl,rfl⟩
  apply (code.call_iff _ _).mpr
  exact active_normal.mpr ⟨_,.done,rfl⟩


/-- No coercion on either side. The receiver is a Symbol, so ordinary
ToString would throw. The second argument of split and the replacement
argument are likewise unconstrained. -/
theorem returns_false (p : Protocol) (receiver : SymbolId) (other : Value)
    (publicCode : Code r h fn p.role.code)
    (live : h.objects o = some (handler r o (p.keyOf r)))
    (distinct : p.checked = true → r.matchSymbol ≠ p.keyOf r) :
    Runs dispatch h (call (.object fn) (.symbol receiver) [.object o,other]) h (.ok (.boolean false)) := by
  rw [publicCode.call_iff,p.role.entry,active_normal]
  let here := entered r fn h
  have installed : here.objects o = some (handler r o (p.keyOf r)) := live
  refine ⟨here,delegated (p := p) (mid := here) (start := here) (fn := o)
    ⟨rfl,rfl⟩ ?_ (self installed) ?_,rfl⟩
  · split
    · exact not_regex installed (distinct (by assumption))
    · rfl
  · have shape : ∃ rest, p.argsFor (.symbol receiver) other = .symbol receiver :: rest := by
      cases p <;> exact ⟨_,rfl⟩
    obtain ⟨rest,shape⟩ := shape
    rw [shape]
    exact hook_result installed receiver rest

/-- A concrete heap fragment discharges both code and override premises.
The rest of the heap, including its context stack, is arbitrary. -/
def exampleHeap (r : Realm) (h : Heap) (p : Protocol) : Heap :=
  let name := p.role.name
  let c := StandardObjects.builtFunction r p.role.code r.functionProto p.role.length name name
  (h.set ⟨0⟩ c).set ⟨1⟩ (handler r ⟨1⟩ (p.keyOf r))

theorem example_run (r : Realm) (h : Heap) (p : Protocol) (receiver : SymbolId) (other : Value)
    (distinct : p.checked = true → r.matchSymbol ≠ p.keyOf r) :
    let start := exampleHeap r h p
    Runs dispatch start (call (.object ⟨0⟩) (.symbol receiver) [.object ⟨1⟩,other])
      start (.ok (.boolean false)) := by
  apply returns_false (r := r) p receiver other _ (Heap.get_set _ _ _) distinct
  exact ⟨_,(Heap.get_other _ _ _ _ (by decide)).trans (Heap.get_set _ _ _),rfl,rfl,rfl⟩

end Protocol
end Ecma262.Runtime.StringAudit
