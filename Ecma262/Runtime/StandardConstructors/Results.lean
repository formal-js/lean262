module

public import Ecma262.Runtime.StandardConstructors.ArrayExecution
public import Ecma262.Runtime.StandardConstructors.Slots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

open TemplateAudit (Arrays Exact)
open ArrayInstances
open DestructuringAudit.Fresh (Ready install data lengthAfter newLength)
open ArrayLiteralAudit (extended)
set_option exponentiation.threshold 2200

namespace Array
variable {c : Cell} {n i : Nat} {vs : List Value}


private theorem allocated {n : Nat}
    (run : Runs δ h (arrayCreate r n (some proto)) final (.ok o)) :
    n < 2^32 ∧ h.objects o = none ∧ final = h.set o (initial r n (some proto)) := by
  rw [create_iff] at run
  split at run
  · obtain ⟨_,free,eq,same⟩ := run
    cases same;exact ⟨by assumption,free,eq⟩
  · cases run.2

def finish (o : ObjectId) (n : Nat) : Program ObjectId := do
  set o lengthKey (.number (Number.ofInt n)) true
  return o

private theorem completed (arrays : Arrays δ) (live : h.objects obj = some c)
    (state : Contents proto i vs c) (small : i+w < 2^32)
    (run : Runs δ h (finish obj (i+w)) final (.ok o)) :
    o = obj ∧ ∃ b, final.objects o = some b ∧ Contents proto (i+w) vs b := by
  obtain ⟨_,_,write,done⟩ := normal_steps run
  cases done
  have holes : Runs δ h (LiteralObjects.accumulateElision o i w) final (.ok (i+w)) :=
    Runs.bind_normal write .done
  have ready : Ready c (lengthAfter i) := by
    rw [lengthAfter,Nat.min_eq_left (by omega)]
    exact state.ready
  have effect := (ArrayLiteralAudit.holes_iff arrays live ready w).mp holes
  rw [ite_eq_left small] at effect
  rw [effect.1]
  exact ⟨rfl,_,Heap.get_set ..,(length_set arrays live state w small).2⟩

def one (o : ObjectId) (v : Value) : Program ObjectId :=
  match v with
  | .number z => do
    let n ← Program.fromResult (arrayLengthArgument z)
    set o lengthKey (.number n) true
    return o
  | _ => do createDataPropertyOrThrow o (key "0") v;finish o 1

private theorem one_done (arrays : Arrays δ) (live : h.objects obj = some c)
    (state : Contents proto 0 [] c) (v : Value) (run : Runs δ h (one obj v) final (.ok o)) :
    o = obj ∧ ∃ n items cell, layout [v] = some (n,items) ∧
      final.objects o = some cell ∧ Contents proto n items cell := by
  by_cases num : v.kind = .number
  · cases v <;> try contradiction
    rename_i z
    simp only [one,arrayLengthArgument] at run
    split at run
    · rename_i valid
      have small : 0 + z.toUint32 < 2^32 := by rw [Nat.zero_add];exact z.bits.isLt
      have good : Runs δ h (finish obj (0+z.toUint32)) final (.ok o) := by
        rw [Nat.zero_add];exact run
      obtain ⟨eq,b,found,contents⟩ := completed arrays live state small good
      rw [Nat.zero_add] at contents
      exact ⟨eq,_,_,_,by simp [layout,valid],found,contents⟩
    · cases run
  · have eq : one obj v = Program.bind (createDataPropertyOrThrow obj (key "0") v)
        (fun _ => finish obj 1) := by cases v <;> first | rfl | contradiction
    rw [eq] at run
    obtain ⟨_,_,wrote,more⟩ := normal_steps run
    obtain ⟨s,render⟩ := Number.ToString.total (Number.ofInt (0 : Nat)) decimal
    have idx := (DestructuringAudit.Fresh.array_index render).mpr ⟨rfl,by decide⟩
    have keyEq := index_unique idx (show Ordinary.arrayIndex (key "0") = some 0 from by decide +kernel)
    rw [←keyEq] at wrote
    obtain ⟨rfl,_⟩ := (state.ready.definition arrays live render v _ _).mp wrote
    have first := state.add v idx render
    obtain ⟨same,b,found,contents⟩ := completed (i := 1) (w := 0) arrays
      (Heap.get_set ..) first (by decide) more
    exact ⟨same,1,[v],b,by cases v <;> first | rfl | contradiction,found,contents⟩

theorem result (arrays : Arrays δ) (args : List Value)
    (run : Runs δ h (create r nt args .array) final (.ok o)) :
    ∃ after proto n items c, Runs δ h (getPrototypeFromConstructor r nt Realm.arrayProto) after (.ok proto) ∧
      after.objects o = none ∧ layout args = some (n,items) ∧
      final.objects o = some c ∧ Contents proto n items c := by
  obtain ⟨next,p,parent,made⟩ := normal_steps run
  match args with
  | [] =>
    obtain ⟨_,free,rfl⟩ := allocated (r := r) (proto := p) (n := 0) made
    exact ⟨_,p,0,[],_,parent,free,rfl,Heap.get_set ..,fresh r p (by decide)⟩
  | [v] =>
    obtain ⟨_,obj,init,rest⟩ := normal_steps made
    obtain ⟨_,free,rfl⟩ := allocated init
    have finish : Runs δ (next.set obj (initial r 0 (some p))) (one obj v) final (.ok o) := by
      cases v <;> exact rest
    obtain ⟨rfl,_,_,_,ok,found,contents⟩ := one_done arrays (Heap.get_set ..)
      (fresh r p (by decide)) v finish
    exact ⟨_,_,_,_,_,parent,free,ok,found,contents⟩
  | a :: b :: rest =>
    obtain ⟨_,obj,init,more⟩ := normal_steps made
    obtain ⟨small,free,rfl⟩ := allocated init
    obtain ⟨last,cell,done,found,state⟩ := filled arrays (Heap.get_set next obj _)
      (fresh r p small) (a::b::rest) (by simp)
    obtain ⟨rfl,eq⟩ := (done _ _).mp more
    cases eq
    exact ⟨_,_,_,_,_,parent,free,by cases a <;> simp only [layout,ite_eq_left small,List.nil_append],found,state⟩

end Array

theorem Installed.array_result (live : Installed r h .array)
    (run : Runs (ecmaDispatch caller opts host policy) h
      (construct r.arrayConstructor args (some nt)) final (.ok o)) :
    ∃ after proto n items c, Runs (ecmaDispatch caller opts host policy) (inside h r .array)
        (getPrototypeFromConstructor r nt Realm.arrayProto) after (.ok proto) ∧
      after.objects o = none ∧ Array.layout args = some (n,items) ∧
      final.objects o = some c ∧ Array.Contents proto n items c := by
  obtain ⟨_,built,rfl⟩ := active_ok.mp ((live.construct_iff args nt).mp run)
  have observation := Array.result (TemplateAudit.ecma _ _ _ _) args built
  exact observation

end Ecma262.Runtime.StandardConstructors
