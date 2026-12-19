import Ecma262.Runtime.RegExpMatchAudit

namespace Checks.RegExpMatchAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpMatchAudit
open ReferenceRecords RegExpReplaceAudit WeakConstructors
open RegExpInstances (index)
open DestructuringAudit.Fresh (data)
open RegExpMatchAudit.Stack (Pop stack)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 800000

variable {r : Realm} {δ : Dispatch} {h : Heap} {obj pop fn result array err : ObjectId}

theorem argument_symbol (sym : SymbolId) :
    run δ (regExpMatch r (.object obj) (.symbol sym)) = ReferenceRecords.failure .typeError ∧
    run δ (regExpSearch r (.object obj) (.symbol sym)) = ReferenceRecords.failure .typeError := by
  rw [run_match,run_search,matchEffect,searchEffect]
  have bad : SubstitutionAudit.str δ r (.symbol sym) = ReferenceRecords.failure .typeError := rfl
  rw [bad,followed_failure,followed_failure]
  exact ⟨rfl,rfl⟩

def frozen (pop : ObjectId) (z : Number) :=
  let c := stack pop JSString.empty .null
  {c with base := c.base.put (key "lastIndex") (index (.number z) false)}

/-- No reset and no restoration are attempted here, despite an
unwritable lastIndex. Only the custom executor changes the heap. -/
theorem frozen_positive (method : SearchEntry r h fn) (entry : Pop r h pop)
    (field : Field r h (.sym r.searchSymbol) fn)
    (live : h.objects obj = some (frozen pop .zero)) (s : JSString) :
    ∃ f c, Runs (ecmaDispatch r) h (publicCall r (.sym r.searchSymbol) (.object obj) [.string s])
      f (.ok (.number Number.one.unaryMinus)) ∧
      f.objects obj = some c ∧ c.base.own (key "lastIndex") = some (index (.number .zero) false) ∧
      c.base.own (key "1") = none := by
  let a := enter h r fn
  let b := Stack.popped a obj (frozen pop .zero) (key "1") 1
  let c := Stack.reduced (frozen pop .zero) (key "1") 1
  have top : Stack.Top (frozen pop .zero) pop 1 (key "1") .null :=
    ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,ArrayCallbacks.Sparse.keyOne⟩
  have first := Stack.getIndex (h := a) (old := .number .zero) (w := false) live rfl rfl rfl r
  have call : execute (ecmaDispatch r) r obj s a b (.ok none) :=
    top.execute (entry.after (final := a) rfl) live s ⟨rfl,rfl⟩
  have found : b.objects obj = some c := Heap.get_set ..
  have last := Stack.getIndex (old := .number .zero) (w := false) found rfl rfl rfl r
  refine ⟨{b with contexts := h.contexts},c,?_,found,rfl,rfl⟩
  apply (public_search method field).mpr
  exact ⟨b,.inl ⟨a,s,⟨rfl,rfl⟩,.inl ⟨_,_,first,
    probe_ok.mpr ⟨a,b,b,b,none,_,⟨rfl,rfl⟩,call,last,⟨rfl,rfl⟩,rfl,rfl⟩⟩⟩,rfl⟩

/-- A read-only negative zero is observably different. The reset
throws before even looking up exec, so the top slot remains present. -/
theorem frozen_negative (method : SearchEntry r h fn)
    (field : Field r h (.sym r.searchSymbol) fn)
    (live : h.objects obj = some (frozen pop .negZero)) (s : JSString)
    (free : h.objects err = none) :
    let f := h.set err (errorCell (r.errorProto (.native .typeError)))
    Runs (ecmaDispatch r) h (publicCall r (.sym r.searchSymbol) (.object obj) [.string s])
      f (.error (.thrown (.object err))) ∧
    f.objects obj = some (frozen pop .negZero) ∧
    (frozen pop .negZero).base.own (key "1") = some (data .null) := by
  intro f
  have distinct : obj ≠ err := by rintro rfl; rw [live] at free; contradiction
  refine ⟨?_,(Heap.get_other _ _ _ _ distinct).trans live,rfl⟩
  let a := enter h r fn
  have read := Stack.getIndex (h := a) (old := .number .negZero) (w := false) live rfl rfl rfl r
  have failed : adjust (ecmaDispatch r) obj (.number .negZero) (.number .zero)
      a a (.error (.fault .typeError)) := by
    change assign _ _ _ _ _ _
    rw [←RegExpMatchAudit.run_assign]
    exact RegExpInstances.reset_failure (h := a) (old := .number .negZero)
      (RegExpInstances.ecma r {} {} none) rfl rfl live rfl
  apply (public_search method field).mpr
  exact ⟨a,a.set err (errorCell (r.errorProto (.native .typeError))),.fault .typeError,
    .inl ⟨a,s,⟨rfl,rfl⟩,.inl ⟨_,_,read,probe_error.mpr (.inl failed)⟩⟩,⟨_,free,rfl,rfl⟩,rfl⟩

def pair : JSString := ⟨[0xd83d,0xde00],by decide⟩

def resultCell : Cell :=
  {base := (Ordinary.create none).put (key "0") (data (.string JSString.empty))}

def Observed (r : Realm) (h : Heap) (obj array : ObjectId) (i : Nat) :=
  ∃ f receiver output,
    Runs (ecmaDispatch r) h (publicCall r (.sym r.matchSymbol) (.object obj) [.string pair])
      f (.ok (.object array)) ∧
    f.objects obj = some receiver ∧ f.objects array = some output ∧
    receiver.base.own (key "lastIndex") = some (index (.number (.ofInt i)) true) ∧
    receiver.base.own lengthKey = some (ArrayInstances.lengthProp 0 true) ∧
    output.base.own (key "0") = some (data (.string JSString.empty)) ∧
    output.base.own lengthKey = some (ArrayInstances.lengthProp 1 true)

/-- Complete public global calls, with an effectful executable custom
exec and no frame premise. Each of the three flag strings has a
concrete expected final position and a single empty output element. -/
theorem empty_match {flags : JSString} {i : Nat}
    (mode : (flags,i) ∈ [(lit "gu",2),(lit "gv",2),(lit "g",1)])
    (method : MatchEntry r h fn) (entry : Pop r h pop)
    (field : Field r h (.sym r.matchSymbol) fn) (ne : pop ≠ obj) (diff : result ≠ obj)
    (live : h.objects obj = some (stack pop flags (.object result)))
    (hit : h.objects result = some resultCell) (free : h.objects array = none) :
    Observed r h obj array i := by
  have conditions : 103 ∈ flags.val ∧
      RegExp.advanceStringIndex pair 0 (RegExpSymbolFn.fullUnicode flags) = i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mode
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨_,_,called,out,recv,pos,len,_⟩ :=
    Stack.global method entry field ne diff live hit rfl rfl rfl conditions.1 free pair
  rw [conditions.2] at pos
  exact ⟨_,_,_,called,recv,out,pos,len,rfl,rfl⟩

end Checks.RegExpMatchAudit
