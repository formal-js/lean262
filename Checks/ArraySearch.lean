import Ecma262.Runtime.ArraySearch
import Checks.Constructors

namespace Checks.ArraySearch
open Ecma262 Runtime RealmLayout RealmStages Runtime.ArraySearch
open Runtime.Flatten (Installed Link publicCall)
open WeakConstructors (enter)
open TemplateAudit (Exact)
open ReferenceRecords (run method)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {args : List Value}
  {o target fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg x value search : Value}
  {i pos len n : Nat} {k : Key} {op : Operation}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem empty_receiver (ins : Installed r h) :
    ArrayPublic.receiver dispatch r (.object r.arrayProto) (enter h r fn) (enter h r fn)
      (.ok (r.arrayProto,0)) := by
  obtain ⟨c,seen,flavor,plain,_,prop⟩ := ins.array
  have read : Exact dispatch (enter h r fn) (get r.arrayProto lengthKey) (enter h r fn)
      (.number .zero) := by
    apply ProxyAudit.exact_data (show (enter h r fn).objects r.arrayProto = some c from seen) _ prop
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,arrayBody,ordinaryBody]
  apply ArrayPublic.receiver_ok.mpr
  exact ⟨_,⟨rfl,rfl⟩,.inl ⟨_,_,Conventions.method_iff.mp read.run,.inl
    ⟨_,.finite 0,⟨rfl,rfl⟩,rfl,rfl⟩⟩⟩

theorem skipped (ins : Installed r h) (kind : op ∈ [.includes,.indexOf,.lastIndexOf]) :
    Runs dispatch h (publicCall r (label op) (.object r.arrayProto) args) h
      (.ok (if op = .includes then .boolean false else ArrayFn.missingIndex)) := by
  obtain ⟨f,link⟩ := ArrayPublic.entry ins (listed op)
  exact (observed_ok ins link).mpr ⟨_,_,_,enter h r f,empty_receiver ins,by decide,
    by rw [empty_search kind]; exact ⟨rfl,rfl⟩,rfl⟩

/-- All installed search operations short-circuit the second argument
on the intrinsic zero-length Array, even if its conversion would throw. -/
theorem initialized (p : Policies) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      Installed r b.heap ∧ ∀ op ∈ [.includes,.indexOf,.lastIndexOf], ∀ args,
        Runs (ecmaDispatch r opts host policy) b.heap
          (publicCall r (label op) (.object r.arrayProto) args) b.heap
          (.ok (if op = .includes then .boolean false else ArrayFn.missingIndex)) := by
  intro r
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have installed : Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  exact ⟨_,_,boot,installed,fun _ kind _ => skipped installed kind⟩

def sparse (n : Nat) : Cell := {base := arrayBase none n,flavor := .array}

theorem hole_receiver (seen : h.objects o = some (sparse n)) (small : n < 2^32) :
    ArrayPublic.receiver dispatch r (.object o) h h (.ok (o,n)) := by
  have read : Exact dispatch h (get o lengthKey) h (.number (.ofInt n)) := by
    apply ProxyAudit.exact_data seen _ (array_new_length none n)
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,sparse,arrayBody,ordinaryBody]
  apply ArrayPublic.receiver_ok.mpr
  obtain ⟨m,eq⟩ := Index.representable n (by omega)
  rw [Index.exact_integer eq] at read
  refine ⟨_,⟨rfl,rfl⟩,.inl ⟨_,_,Conventions.method_iff.mp read.run,.inl
    ⟨_,.finite (Number.finite false m).intForBits,⟨rfl,rfl⟩,rfl,?_⟩⟩⟩
  rw [Number.intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < Number.scale)]
  change _ = Except.ok (min (2^53-1) n)
  rw [Nat.min_eq_right (by omega : n ≤ 2^53-1)]

theorem empty_slot (seen : h.objects o = some (sparse n)) (small : n < 2^32) :
    Runs dispatch h (get o (key "0")) h (.ok .undefined) ∧
    Runs dispatch h (hasProperty o (key "0")) h (.ok false) := by
  obtain ⟨_,route⟩ := TemplateAudit.ecma initial opts host policy h o (sparse n)
    (show Invariants.arrayObject (sparse n) from Invariants.new_array none n small)
  have missing : Runs dispatch h (invoke o (.own (key "0"))) h (.ok none) :=
    (ArrayInstances.method_iff (p := .done none) seen route rfl).mpr .done
  have proto : Runs dispatch h (invoke o .getProto) h (.ok none) :=
    (ArrayInstances.method_iff (p := .done none) seen route rfl).mpr .done
  constructor
  · apply (ArrayInstances.method_iff (p := ordinaryGet o (key "0") (.object o)) seen route rfl).mpr
    exact Runs.bind_normal missing (Runs.bind_normal proto .done)
  · apply (ArrayInstances.method_iff (p := ordinaryHas o (key "0")) seen route rfl).mpr
    exact Runs.bind_normal (Runs.bind_normal missing .done) (Runs.bind_normal proto .done)

theorem spelling_zero : Index.Spelling (key "0") 0 := Ecma262.Index.zero_spelling

theorem spelling_one : Index.Spelling (key "1") 1 := by
  refine ⟨_,rfl,?_⟩
  rw [NumberFormat.digits_single (by decide)]
  rfl

theorem sparse_calls (ins : Installed r h) (seen : h.objects o = some (sparse 1)) :
    Runs dispatch h (publicCall r (lit "includes") (.object o) [.undefined]) h
      (.ok (.boolean true)) ∧
    Runs dispatch h (publicCall r (lit "indexOf") (.object o) [.undefined]) h
      (.ok ArrayFn.missingIndex) ∧
    Runs dispatch h (publicCall r (lit "lastIndexOf") (.object o) [.undefined]) h
      (.ok ArrayFn.missingIndex) ∧
    Runs dispatch h (publicCall r (lit "at") (.object o) [.number (.inf true)]) h
      (.ok .undefined) := by
  obtain ⟨f,a⟩ := ArrayPublic.entry ins (listed .includes)
  obtain ⟨g,b⟩ := ArrayPublic.entry ins (listed .indexOf)
  obtain ⟨j,c⟩ := ArrayPublic.entry ins (listed .lastIndexOf)
  obtain ⟨u,d⟩ := ArrayPublic.entry ins (listed .getAt)
  have snap (fn : ObjectId) : ArrayPublic.receiver dispatch r (.object o) (enter h r fn)
      (enter h r fn) (.ok (o,1)) := hole_receiver seen (by decide)
  have absent (fn : ObjectId) : probe dispatch o .strict .undefined 0
      (enter h r fn) (enter h r fn) (.ok false) :=
    probe_absent spelling_zero (by decide) (empty_slot (h := enter h r fn) seen (by decide)).2
  have success (fn : ObjectId) : probe dispatch o .includes .undefined 0
      (enter h r fn) (enter h r fn) (.ok true) :=
    probe_get (search := .undefined) spelling_zero (by decide)
      (empty_slot (h := enter h r fn) seen (by decide)).1
  have strict (fn : ObjectId) : scan dispatch o .strict .undefined [0]
      (enter h r fn) (enter h r fn) (.ok ArrayFn.missingIndex) :=
    scan_cons.mpr (.inr (.inr ⟨_,absent fn,rfl,rfl⟩))
  refine ⟨(observed_ok ins a).mpr ⟨_,_,_,enter h r f,snap f,by decide,?_,rfl⟩,
    (observed_ok ins b).mpr ⟨_,_,_,enter h r g,snap g,by decide,?_,rfl⟩,
    (observed_ok ins c).mpr ⟨_,_,_,enter h r j,snap j,by decide,?_,rfl⟩,
    (observed_ok ins d).mpr ⟨_,_,_,enter h r u,snap u,by decide,?_,rfl⟩⟩
  · refine .inl ⟨_,.finite 0,.inl ⟨_,.nan,⟨rfl,rfl⟩,rfl,rfl⟩,?_⟩
    exact scan_cons.mpr (.inl ⟨success f,rfl⟩)
  · exact .inl ⟨_,.finite 0,.inl ⟨_,.nan,⟨rfl,rfl⟩,rfl,rfl⟩,strict g⟩
  · exact strict j
  · exact .inl ⟨_,.inf true,.inl ⟨_,.inf true,⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩

theorem negative_infinity :
    ArrayFn.inRange len (.inf true) = none ∧
    Extended.clamp len (.inf true) = 0 ∧ ArrayFn.reverseCount len (.inf true) = 0 :=
  ⟨rfl,rfl,rfl⟩

theorem positive_infinity :
    ArrayFn.inRange len (.inf false) = none ∧
    Extended.clamp len (.inf false) = len ∧ ArrayFn.reverseCount len (.inf false) = len :=
  ⟨rfl,rfl,rfl⟩

theorem negative_fraction :
    let half := Number.finite true ⟨1022 * 2^52,by decide⟩
    absolute len (NumberAudit.count half) = .finite 0 := by intro; rfl

theorem same_nan :
    Runtime.ArraySearch.compare .includes (.number .nan) (.number .nan) = true ∧
    Runtime.ArraySearch.compare .strict (.number .nan) (.number .nan) = false := by decide
theorem opposite_zeros :
    Runtime.ArraySearch.compare .includes (.number .zero) (.number .negZero) = true ∧
    Runtime.ArraySearch.compare .strict (.number .zero) (.number .negZero) = true := by decide

open DestructuringAudit.Fresh (install data)
open ArrayInstances (initial)

theorem small_format (i : Nat) (small : i < 10) {s : JSString}
    (digits : s.val = [⟨48+i,by omega⟩]) : Number.ToString (.ofInt i) decimal s := by
  obtain ⟨text,repr⟩ := Number.ToString.total (.ofInt i) decimal
  have eq : text = s := Subtype.ext ((Index.ofInt_digits i (by omega) repr).trans
    ((NumberFormat.digits_single small).trans digits.symm))
  exact eq ▸ repr

/-- A hole at index 0 becomes a real enumerable data property with
value undefined. The replacement is installed at relative index -1. -/
theorem sparse_with (ins : Installed r h) (seen : h.objects o = some (sparse 2))
    (fresh : h.objects target = none) (w : Value) :
    ∃ last c, Runs dispatch h
      (publicCall r (lit "with") (.object o) [.number (.ofInt (-1)),w]) last (.ok (.object target)) ∧
      last.objects target = some c ∧ c.base.prototype = some r.arrayProto ∧
      c.base.own (key "0") = some (data .undefined) ∧ c.base.own (key "1") = some (data w) ∧
      c.base.own lengthKey = some (ArrayInstances.lengthProp 2 true) := by
  obtain ⟨f,link⟩ := ArrayPublic.entry ins (listed .replaceAt)
  let start := enter h r f
  let a := ArrayInstances.initial r 2
  let b := install a 2 0 (key "0") .undefined
  let c := install b 2 1 (key "1") w
  let first := start.set target a
  let next := first.set target b
  let last := next.set target c
  have diff : o ≠ target := by intro eq; rw [eq,fresh] at seen; contradiction
  have original : first.objects o = some (sparse 2) :=
    (Heap.get_other start target o a diff).trans seen
  have read : Runs dispatch first (get o (key "0")) first (.ok .undefined) :=
    (empty_slot original (by decide)).1
  have fmt0 := small_format 0 (by decide) (s := lit "0") rfl
  have fmt1 := small_format 1 (by decide) (s := lit "1") rfl
  have ready := initial_ready r (len := 2) (by decide)
  have write0 : DestructuringAudit.define dispatch target (key "0") .undefined
      first next (.ok ()) := by
    rw [← DestructuringAudit.run_define]
    exact (ready.definition (TemplateAudit.ecma initial opts host policy)
      (Heap.get_set start target a) fmt0 .undefined).run
  have ready1 : DestructuringAudit.Fresh.Ready b 2 := (ready.install fmt0 .undefined).ready
  have write1 : DestructuringAudit.define dispatch target (key "1") w
      next last (.ok ()) := by
    rw [← DestructuringAudit.run_define]
    exact (ready1.definition (TemplateAudit.ecma initial opts host policy)
      (Heap.get_set first target b) fmt1 w).run
  refine ⟨{last with contexts := h.contexts},c,?_,Heap.get_set next target c,rfl,rfl,rfl,rfl⟩
  refine (observed_ok ins link).mpr ⟨start,_,_,last,hole_receiver seen (by decide),by decide,?_,rfl⟩
  refine .inl ⟨start,.finite 1,.inl ⟨_,.finite true ⟨1023 * 2^52,by decide⟩,⟨rfl,rfl⟩,rfl,rfl⟩,?_⟩
  refine replace_ok.mpr ⟨1,target,rfl,by decide,by decide,fresh,?_⟩
  refine history_iff.mpr ⟨rfl,[⟨0,lit "0",.undefined,first,first⟩,⟨1,lit "1",w,next,next⟩],rfl,?_⟩
  change history dispatch o target 1 w first [⟨0,lit "0",.undefined,first,first⟩,⟨1,lit "1",w,next,next⟩] last
  simp only [history,Row.key,source,Nat.zero_ne_one,ite_false,ite_true]
  exact ⟨trivial,fmt0,Conventions.method_iff.mp read,next,write0,
    rfl,fmt1,⟨rfl,rfl⟩,last,write1,rfl⟩

end Checks.ArraySearch
