module

public import Ecma262.Runtime.MathAudit.Installation
public import Ecma262.Runtime.WeakConstructors.Dispatch

@[expose] public section

namespace Ecma262.Runtime.MathAudit
open StandardObjects
open StringInstances (Query)
open WeakConstructors (Entry enter wrap)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The name used by the corresponding specification clause. -/
def name : MathMethod → JSString
  | .abs => lit "abs" | .atan2 => lit "atan2" | .ceil => lit "ceil" | .clz32 => lit "clz32"
  | .floor => lit "floor" | .fround => lit "fround" | .f16round => lit "f16round"
  | .hypot => lit "hypot" | .imul => lit "imul" | .max => lit "max" | .min => lit "min"
  | .pow => lit "pow" | .round => lit "round" | .sign => lit "sign" | .sqrt => lit "sqrt"
  | .sumPrecise => lit "sumPrecise" | .trunc => lit "trunc"
  | .unary .acos => lit "acos" | .unary .acosh => lit "acosh" | .unary .asin => lit "asin"
  | .unary .asinh => lit "asinh" | .unary .atan => lit "atan" | .unary .atanh => lit "atanh"
  | .unary .cbrt => lit "cbrt" | .unary .cos => lit "cos" | .unary .cosh => lit "cosh"
  | .unary .exp => lit "exp" | .unary .expm1 => lit "expm1" | .unary .log => lit "log"
  | .unary .log1p => lit "log1p" | .unary .log2 => lit "log2" | .unary .log10 => lit "log10"
  | .unary .sin => lit "sin" | .unary .sinh => lit "sinh" | .unary .tan => lit "tan"
  | .unary .tanh => lit "tanh"

def arity : MathMethod → Nat
  | .atan2 | .hypot | .imul | .max | .min | .pow => 2
  | _ => 1

theorem method_row (op : MathMethod) : Row.method (name op) (arity op) (.math op) ∈ rows := by
  have mem : (name op,arity op,op) ∈ mathMethods := by
    cases op with
    | unary fn => cases fn <;> decide +kernel
    | _ => decide +kernel
  rcases List.mem_append.mp mem with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_,h,rfl⟩)))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {op : MathMethod} {fn err : ObjectId}
  {args : List Value} {recv : Value} {out : Outcome Value}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Target.read (target : Target r h c)
    (desc : c.base.own k = some ⟨.data v w,false,cfg⟩) :
    Query dispatch h (get r.mathObject k) v := by
  have outer : (dispatch).body h.contexts r.mathObject c (.get k (.object r.mathObject)) =
      some (ordinaryGet r.mathObject k (.object r.mathObject)) := by
    simp [ecmaDispatch,runtimeDispatch,target.flavor,target.plain,objectDispatch,ordinaryBody]
  have inner : (dispatch).body h.contexts r.mathObject c (.own k) =
      some (.done (some ⟨.data v w,false,cfg⟩)) := by
    simp [ecmaDispatch,runtimeDispatch,target.flavor,target.plain,objectDispatch,ordinaryBody,desc]
  have own : Query dispatch h (invoke r.mathObject (.own k)) (some ⟨.data v w,false,cfg⟩) :=
    fun _ _ => (StringInstances.invoke_iff target.found inner).trans (StringInstances.Query.done _ _ _ _ _)
  intro after answer
  rw [get,StringInstances.invoke_iff target.found outer]
  unfold ordinaryGet
  refine own.bind_iff.trans ?_
  exact StringInstances.Query.done _ _ _ _ _

theorem Installed.constant (installed : Installed r h) (mem : (s,n) ∈ mathConstants) :
    Query dispatch h (get r.mathObject (.str s)) (.number n) := by
  obtain ⟨c,target,_,all⟩ := installed.object
  have m : Row.constant s n ∈ rows :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩))))
  exact target.read (all _ m)

theorem Installed.tag (installed : Installed r h) :
    Query dispatch h (get r.mathObject (.sym r.tagSymbol)) (.string (lit "Math")) := by
  obtain ⟨c,target,_,all⟩ := installed.object
  have m : Row.tag ∈ rows := List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (.head _))))
  exact target.read (all _ m)

def Linked (r : Realm) (h : Heap) (op : MathMethod) (fn : ObjectId) :=
  Entry r h fn (.math op) (name op) (arity op) false

def Random (r : Realm) (h : Heap) (fn : ObjectId) :=
  Entry r h fn .mathRandom (lit "random") 0 false

theorem Installed.select (installed : Installed r h) (op : MathMethod) :
    ∃ fn, Query dispatch h (get r.mathObject (.str (name op))) (.object fn) ∧
      Linked r h op fn := by
  obtain ⟨c,target,_,all⟩ := installed.object
  obtain ⟨fn,_,desc,live⟩ := all _ (method_row op)
  exact ⟨fn,target.read desc,⟨_,live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem Installed.select_random (installed : Installed r h) :
    ∃ fn, Query dispatch h (get r.mathObject (key "random")) (.object fn) ∧
      Random r h fn := by
  obtain ⟨c,target,_,all⟩ := installed.object
  have m : randomRow ∈ rows := List.mem_append_left _ (List.mem_append_right _ (.head _))
  obtain ⟨fn,_,desc,live⟩ := all _ m
  exact ⟨fn,target.read desc,⟨_,live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem Installed.lookup (installed : Installed r h) (op : MathMethod) :
    ∃ fn, Runs dispatch h (get r.mathObject (.str (name op))) h (.ok (.object fn)) ∧
      Linked r h op fn := by
  obtain ⟨fn,look,link⟩ := installed.select (initial := initial) (opts := opts)
    (host := host) (policy := policy) op
  exact ⟨fn,(look _ _).mpr ⟨rfl,rfl⟩,link⟩

theorem Installed.random (installed : Installed r h) :
    ∃ fn, Runs dispatch h (get r.mathObject (key "random")) h (.ok (.object fn)) ∧
      Random r h fn := by
  obtain ⟨fn,look,link⟩ := installed.select_random (initial := initial) (opts := opts)
    (host := host) (policy := policy)
  exact ⟨fn,(look _ _).mpr ⟨rfl,rfl⟩,link⟩

theorem Linked.call_iff (link : Linked r h op fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    Runs dispatch h (wrap r fn (mathMethod r op args)) final out :=
  WeakConstructors.Entry.call_iff link

theorem Linked.typeError (link : Linked r h op fn)
    (run : Runs dispatch (enter h r fn) (mathMethod r op args) final (.error (.fault .typeError)))
    (fresh : final.objects err = none) :
    Runs dispatch h (call (.object fn) recv args)
      {(final.set err (errorCell (r.errorProto (.native .typeError)))) with contexts := h.contexts}
      (.error (.thrown (.object err))) :=
  link.call_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_fault r fresh))

def sampled (h : Heap) (k : Nat) : Heap :=
  {h with randomCounts := fun j => if j = k then h.randomCounts j + 1 else h.randomCounts j}

def CommandResult (δ : Dispatch) : {α : Type} → Command α → Heap → Heap → Outcome α → Prop
  | _, .contexts, h, g, v => g = h ∧ v = .ok h.contexts
  | _, .replaceContexts stack, h, g, v => g = {h with contexts := stack} ∧ v = .ok ()
  | _, .random k, h, g, v => ∃ source, δ.host.random = some source ∧ g = sampled h k ∧
      v = .ok (source.stream k (h.randomCounts k))
  | _,_,_,_,_ => True

theorem command {δ : Dispatch} {cmd : Command α} {result : Outcome α}
    (step : Executes δ h cmd final result) : CommandResult δ cmd h final result := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩ | exact ⟨_,by assumption,rfl,rfl⟩

theorem Linked.result (link : Linked r h op fn) (body : mathMethod r op args = .done v) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    final = h ∧ out = .ok v := by
  rw [link.call_iff,body]
  constructor
  · intro run
    cases run with
    | step a run =>
      obtain ⟨rfl,rfl⟩ := command a
      cases run with
      | step a run =>
        obtain ⟨rfl,rfl⟩ := command a
        cases run with
        | step a run =>
          obtain ⟨rfl,rfl⟩ := command a
          cases run
          exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .step .contexts (.step .replaceContexts (.step .replaceContexts .done))

end Ecma262.Runtime.MathAudit
