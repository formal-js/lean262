module

public import Ecma262.Runtime.SymbolAudit.Prototype
public import Ecma262.Runtime.Instances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SymbolAudit
open StandardObjects CollectionKeys.Methods

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r caller : Realm} {h : Heap} {fn o : ObjectId} {op : Op}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {s : SymbolId} {δ : Dispatch}

def box (r : Realm) (h : Heap) (o : ObjectId) (s : SymbolId) :=
  h.set o (Instances.wrapper r.symbolProto (.symbol s))

theorem At.boxed (entry : At r h op fn) (fresh : h.objects o = none) (s : SymbolId) :
    At r (box r h o s) op fn := by
  have ne : op.target r ≠ o := by
    intro same
    have prop := entry.1
    simp [own,same,fresh] at prop
  refine ⟨?_,entry.2.after (Heap.get_other _ _ _ _ (entry.2.fresh_ne fresh))⟩
  simp only [own,box,Heap.get_other _ _ _ _ ne]
  exact entry.1

/-- An ordinary get on the fresh wrapper, including invocation of an
inherited getter with the original receiver. -/
private theorem inherited (installed : Installed r h)
    (fresh : h.objects o = none) {k : Key} {prop : Property} {v : Value}
    (data : own h r.symbolProto k = some prop)
    (result : Runs (ecmaDispatch caller opts host policy) (box r h o s)
      (match prop.fields with
      | .data x _ => .done x
      | .accessor none _ => .done .undefined
      | .accessor (some g) _ => call (.object g) (.object o)) (box r h o s) (.ok v)) :
    Runs (ecmaDispatch caller opts host policy) (box r h o s) (Runtime.get o k) (box r h o s) (.ok v) := by
  let wrapper := Instances.wrapper r.symbolProto (.symbol s)
  have live : (box r h o s).objects o = some wrapper := Heap.get_set ..
  obtain ⟨c,seen,flavor,untyped,_⟩ := installed.prototype
  have ne : r.symbolProto ≠ o := by intro eq; rw [eq,fresh] at seen; contradiction
  have still : (box r h o s).objects r.symbolProto = some c :=
    (Heap.get_other _ _ _ _ ne).trans seen
  simp only [own,seen,Option.bind] at data
  refine .step (.invoke live (body := ordinaryGet o k (.object o)) rfl ?_) .done
  refine .step (.invoke live (body := .done none) rfl .done) ?_
  refine .step (.invoke live (body := .done (some r.symbolProto)) rfl .done) ?_
  refine .step (.invoke still (body := ordinaryGet r.symbolProto k (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody]
  refine .step (.invoke still (body := .done (some prop)) ?_ .done) result
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody,data]

theorem At.primitive_call (entry : At r h .primitive fn)
    (getter : Runs (ecmaDispatch caller opts host policy) h
      (Runtime.get o (.sym r.options.toPrimitiveSymbol)) h (.ok (.object fn)))
    (valid : Receiver h (.object o) s) (hint : Hint) :
    Runs (ecmaDispatch caller opts host policy) h (interpret (toPrimitive r.options (.object o) hint)) h
      (.ok ⟨.symbol s,by simp [Value.kind]⟩) := by
  obtain ⟨c,found,_,_,callable,_⟩ := entry.2.live
  have invoked := entry.value (caller := caller) (opts := opts) (host := host) (policy := policy)
    (.inr rfl) valid [.string hint.text]
  change Runs _ _ (Program.bind (read fn) (fun c =>
    if c.callable then invoke fn (.call (.object o) [.string hint.text]) else .raise .typeError)) _ _
    at invoked
  rw [read_at found,callable,ite_eq_left rfl] at invoked
  apply Runs.bind_normal getter
  refine .step (.read found) ?_
  simp only [Program.bind,callable]
  apply Runs.bind_normal invoked
  exact .done

/-- The ordinary, unmodified Symbol wrapper uses the same conversion for
all hints. Property keys preserve the Symbol. ToString and ToNumber of
that wrapper both fail after obtaining the primitive value. -/
theorem boxed (installed : Installed r h) (fresh : h.objects o = none) (s : SymbolId) :
    let d := ecmaDispatch caller opts host policy
    let f := box r h o s
    Runs d h (toObject r (.symbol s)) f (.ok o) ∧
    Runs d f (Runtime.get o (key "description")) f
      (.ok (((h.symbolDescriptions s).map Value.string).getD .undefined)) ∧
    Runs d f (Runtime.get o (.sym r.tagSymbol)) f (.ok (.string (lit "Symbol"))) ∧
    (∀ hint, Runs d f (interpret (toPrimitive r.options (.object o) hint)) f
      (.ok ⟨.symbol s,by simp [Value.kind]⟩)) ∧
    Runs d f (interpret (toPropertyKey r.options (.object o))) f (.ok (.sym s)) ∧
    Runs d f (interpret (toJSString r.options (.object o))) f (.error (.fault .typeError)) ∧
    Runs d f (interpret (toNumber r.options (.object o))) f (.error (.fault .typeError)) := by
  intro d f
  have valid : Receiver f (.object o) s :=
    .boxed (c := Instances.wrapper r.symbolProto (.symbol s)) (Heap.get_set ..) rfl
  obtain ⟨getter,desc⟩ := installed.methods .description
  obtain ⟨hook,entry⟩ := installed.methods .primitive
  have read : Runs d f (Runtime.get o (.sym r.options.toPrimitiveSymbol)) f (.ok (.object hook)) :=
    inherited installed fresh entry.1 .done
  have all := (entry.boxed fresh s).primitive_call read valid
  refine ⟨.step (.alloc fresh) .done,inherited installed fresh desc.1 ?_,
    inherited installed fresh installed.tag .done,all,?_,?_,?_⟩
  · exact (desc.boxed fresh s).description valid []
  · unfold toPropertyKey
    rw [show @Bind.bind Eval _ _ _ = @Eval.bind _ _ from rfl,interpret_bind]
    exact Runs.bind_normal (all .string) .done
  · unfold toJSString
    rw [show @Bind.bind Eval _ _ _ = @Eval.bind _ _ from rfl,interpret_bind]
    exact Runs.bind_normal (all .string) .done
  · unfold toNumber
    rw [show @Bind.bind Eval _ _ _ = @Eval.bind _ _ from rfl,interpret_bind]
    exact Runs.bind_normal (all .number) .done

end Ecma262.Runtime.SymbolAudit
