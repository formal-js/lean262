module

public import Ecma262.Runtime.ObjectLists.Plain

@[expose] public section

namespace Ecma262.Runtime.ObjectLists.Partial
open ReferenceRecords WeakConstructors
open StandardConstructors.Generic (readOwn)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The symbol is created first, but the string is visited first. -/
def input (s : SymbolId) (v : Value) : Cell :=
  {base := ((Ordinary.create none).put (.sym s) ⟨.data .null true,true,true⟩).put
    (key "x") ⟨.data v true,true,true⟩}

def target (s : SymbolId) : Cell :=
  {base := ((Ordinary.create none).put (.sym s) ⟨.data .undefined false,true,true⟩).put
    (key "x") ⟨.data .undefined true,false,true⟩}

def changed (s : SymbolId) (v : Value) : Cell :=
  {target s with base := (target s).base.put (key "x") ⟨.data v true,false,true⟩}

variable {r initial : Realm} {h : Heap} {src dst err : ObjectId} {s : SymbolId} {v : Value}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem order (s : SymbolId) (v : Value) :
    (input s v).base.ownPropertyKeys = [key "x",.sym s] := by
  have ord : (input s v).base.order = [.sym s,key "x"] := rfl
  have non : Ordinary.arrayIndex (key "x") = none := by decide +kernel
  rw [Ordinary.ownPropertyKeys,ord]
  simp only [List.filterMap_cons,List.filterMap_nil,non,Option.map_none]
  simp only [List.filter_cons, List.filter_nil]
  simp only [key] at non ⊢
  simp [non, show Ordinary.arrayIndex (.sym s) = none from rfl]

theorem input_symbol (s : SymbolId) (v : Value) :
    (input s v).base.own (.sym s) = some ⟨.data .null true,true,true⟩ := by
  simp [input,Ordinary.put,key]

theorem stored (found : h.objects dst = some (target s)) (v : Value) :
    method dispatch dst (.set (key "x") v (.object dst)) h (h.set dst (changed s v)) (.ok true) := by
  have own : Runs dispatch h (invoke dst (.own (key "x"))) h
      (.ok (some ⟨.data .undefined true,false,true⟩)) :=
    .step (.invoke found (body := .done _) rfl .done) .done
  refine ⟨_,ordinarySet dst (key "x") v (.object dst),found,rfl,?_⟩
  apply Runs.bind_normal own
  apply Runs.bind_normal own
  exact .step (.invoke found (body := saveChange dst (target s) (true,(changed s v).base)) rfl
    (.step (.write found) .done)) .done

theorem refused (found : h.objects dst = some (changed s v)) :
    method dispatch dst (.set (.sym s) .null (.object dst)) h h (.ok false) := by
  have val : (changed s v).base.own (.sym s) = some ⟨.data .undefined false,true,true⟩ := by
    simp [changed,target,Ordinary.put,key]
  refine ⟨_,ordinarySet dst (.sym s) .null (.object dst),found,rfl,?_⟩
  refine .step (.invoke found (body := .done _) rfl .done) ?_
  rw [val]
  exact .done

theorem copied (fromSource : h.objects src = some (input s v))
    (toTarget : h.objects dst = some (target s)) :
    copy dispatch r (.object src) [] (strictSet dispatch dst) h (h.set dst (changed s v))
      (.error (.fault .typeError)) := by
  have ne : src ≠ dst := by
    intro eq
    subst src
    rw [fromSource] at toTarget
    have bad := congrArg (fun c : Cell => c.base.own (.sym s)) (Option.some.inj toTarget)
    simp [input,target,Ordinary.put,key] at bad
  let f := h.set dst (changed s v)
  have other : f.objects src = some (input s v) := (Heap.get_other _ _ _ _ ne).trans fromSource
  have first : method dispatch src (.get (key "x") (.object src)) h h (.ok v) := by
    rw [←run_invoke]
    exact readOwn (k := key "x") (w := true) (e := true) (config := true) fromSource rfl rfl rfl
  have second : method dispatch src (.get (.sym s) (.object src)) f f (.ok .null) := by
    rw [←run_invoke]
    exact readOwn (k := .sym s) (w := true) (e := true) (config := true) other rfl rfl (input_symbol ..)
  simp only [copy,reduceCtorEq,or_self,ite_false,objectFor,followed_success]
  rw [resume (snapshot fromSource ⟨rfl,rfl⟩),order,walk]
  refine .inl ⟨f,(),?_,?_⟩
  · exact .inl ⟨h,_,⟨_,_,fromSource,rfl,.done⟩,
      .inl ⟨h,v,first,.inl ⟨_,_,stored toTarget v,rfl,rfl⟩⟩⟩
  · rw [walk]
    have query : method dispatch src (.own (.sym s)) f f
        (.ok (some ⟨.data .null true,true,true⟩)) := by
      rw [←input_symbol s v]; exact ⟨_,_,other,rfl,.done⟩
    exact .inr ⟨_,.inl ⟨f,_,query,
      .inl ⟨f,.null,second,.inl ⟨f,_,refused (Heap.get_set h dst (changed s v)),rfl,rfl⟩⟩⟩,rfl⟩

/-- The null and undefined sources are skipped. A read-only symbol
on the target rejects the second write. No later source is needed. -/
theorem stopped (fromSource : h.objects src = some (input s v))
    (toTarget : h.objects dst = some (target s)) (rest : List Value) :
    assign dispatch r (.object dst) (.null :: .undefined :: .object src :: rest)
      h (h.set dst (changed s v)) (.error (.fault .typeError)) := by
  rw [assign,objectFor,followed_success]
  apply followed_error.mpr
  left
  rw [walk,source,copy,ite_eq_left (.inl rfl),followed_success,
    walk,source,copy,ite_eq_left (.inr rfl),followed_success,walk]
  exact .inr ⟨_,copied fromSource toTarget,rfl⟩

/-- In a public call, the TypeError is created in the method's realm,
and the first write remains visible after unwinding. -/
theorem public_stopped (ins : ObjectPublic.Installed r h)
    (fromSource : h.objects src = some (input s v)) (toTarget : h.objects dst = some (target s))
    (fresh : h.objects err = none) (recv : Value) (rest : List Value) :
    ∃ f, Runs dispatch h (ObjectPublic.publicCall r (.ctor .assign) recv
      (.object dst :: .null :: .undefined :: .object src :: rest)) f (.error (.thrown (.object err))) ∧
      f.contexts = h.contexts ∧ f.objects err = some (errorCell (r.errorProto (.native .typeError))) ∧
      f.objects dst = some (changed s v) := by
  let args : List Value := .object dst :: .null :: .undefined :: .object src :: rest
  obtain ⟨fn,_,bridge⟩ := installed (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins .assign recv args
  have diff : err ≠ dst := by intro eq; subst err; rw [toTarget] at fresh; cases fresh
  let m := (enter h r fn).set dst (changed s v)
  let z := m.set err (errorCell (r.errorProto (.native .typeError)))
  have free : m.objects err = none := (Heap.get_other _ _ _ _ diff).trans fresh
  refine ⟨{z with contexts := h.contexts},(bridge _ _).mpr ?_,rfl,Heap.get_set ..,
    (Heap.get_other _ _ _ _ diff.symm).trans (Heap.get_set ..)⟩
  exact ⟨m,z,.fault .typeError,stopped (h := enter h r fn) fromSource toTarget rest,
    ⟨err,free,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.ObjectLists.Partial
