module

public import Ecma262.Runtime.StringInstances
public import Ecma262.Runtime.Installation
public import Ecma262.Runtime.RealmAudit.Index

@[expose] public section

namespace Ecma262.Runtime.Installation.Trace
open Conformance RealmStages
set_option maxRecDepth 8192

def builtin (c : Cell) : Bool :=
  match c.flavor with
  | .builtin _ => true
  | _ => false

def check (exception : Option ObjectId) (o : ObjectId) (c : Cell) : Bool :=
  (!c.callable || builtin c) &&
    (exception == some o ||
      ((c.base.own (key "caller")).isNone && (c.base.own (key "arguments")).isNone))

def scan (exception : Option ObjectId) (s : State) : Bool :=
  (List.range s.next).all fun n =>
    (s.heap.objects ⟨n⟩).all (check exception ⟨n⟩)

def Clean (exception : Option ObjectId) (h : Heap) : Prop :=
  ∀ o c, h.objects o = some c →
    (c.callable = true → ∃ code, c.flavor = .builtin code) ∧
    (exception ≠ some o → c.base.own (key "caller") = none ∧
      c.base.own (key "arguments") = none)

theorem sound {s : State} (free : Clear s) (ok : scan e s = true) : Clean e s.heap := by
  intro o c found
  have below := Nat.lt_of_not_ge fun high => by rw [free o high] at found; contradiction
  have pass := List.all_eq_true.mp ok o.id (List.mem_range.mpr below)
  change (s.heap.objects o).all (check e o) = true at pass
  rw [found] at pass
  change check e o c = true at pass
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    Option.isNone_iff_eq_none] at pass
  refine ⟨fun call => ?_,fun ne => pass.2.resolve_left ne⟩
  have tag := pass.1.resolve_left (by simp [call])
  unfold builtin at tag
  split at tag
  · exact ⟨_,by assumption⟩
  · contradiction

def finish (r : Realm) := Program.bind
  (rest r r.browser r.browser false {} true).program
  (fun _ => (startup r {} .concurrent).program)

theorem factor (r : Realm) :
    initializeHostDefinedRealm r {} = Program.bind (stage r) (fun _ => finish r) := by
  rw [startup_eq r false false false true {} .concurrent,Bool.or_false,
    factor_rest,Program.bind_assoc]
  rfl

theorem finish_run {r : Realm} {s a b : State} (free : Clear s)
    (found : checkpoints r s {} .concurrent = some (a,b)) :
    Runs (stageDispatch r) s.heap (finish r) b.heap (.ok ()) := by
  simp only [checkpoints,runRest,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at found
  obtain ⟨m,⟨⟨_,x⟩,hx,rfl⟩,⟨_,y⟩,hy,eq⟩ := found
  cases eq
  obtain ⟨mid,one⟩ := (rest r r.browser r.browser false {} true).sound _ _ () free hx
  exact Runs.bind_normal (k := fun _ => (startup r {} .concurrent).program) one
    ((startup r {} .concurrent).sound _ _ () mid hy).2

variable {r : Realm} {before mid last : Heap}

structure Stages (r : Realm) (before mid last : Heap) : Prop where
  first : Runs (stageDispatch r) before (stage r) mid (.ok ())
  second : Runs (stageDispatch r) mid (finish r) last (.ok ())

def history (before mid last : Heap) : Nat → Heap
  | 0 => before
  | 1 => mid
  | _+2 => last

def trace (s : Stages r before mid last) : Objects (stageDispatch r) where
  heaps := history before mid last
  origin n o := if ((history before mid last (n+1)).objects o).any builtin then
    .builtin else .other
  steps := by
    intro n
    match n with
    | 0 => exact ⟨_,_,_,s.first⟩
    | 1 => exact ⟨_,_,_,s.second⟩
    | _+2 => exact ⟨Unit,.done (),.ok (),.done⟩

structure Inspected (r : Realm) (before mid last : Heap) : Prop where
  empty : ∀ o, before.objects o = none
  early : Clean none mid
  late : Clean (some r.functionProto) last
  existing : (mid.objects r.functionProto).isSome = true

theorem creation (s : Stages r before mid last) (clean : Inspected r before mid last)
    (n o c) (fresh : (trace s).newAt n o c) : creationAllowed ((trace s).origin n o) c := by
  suffices c.base.own (key "caller") = none ∧ c.base.own (key "arguments") = none from
    ⟨fun _ => this,fun _ => this.1⟩
  obtain ⟨old,new⟩ := fresh
  change (history before mid last n).objects o = none at old
  change (history before mid last (n+1)).objects o = some c at new
  match n with
  | 0 => exact (clean.early o c new).2 (by simp)
  | 1 =>
    apply (clean.late o c new).2
    intro eq
    cases eq
    have live := clean.existing
    change mid.objects r.functionProto = none at old
    rw [old] at live
    contradiction
  | n+2 =>
    change last.objects o = none at old
    change last.objects o = some c at new
    rw [old] at new
    contradiction

theorem own {h h' : Heap} {o : ObjectId} {c : Cell} {code : Builtin} {p : Property}
    (found : h.objects o = some c) (tag : c.flavor = .builtin code)
    (run : Executes (stageDispatch r) h (.invoke o (.own (key "caller"))) h' (.ok (some p))) :
    c.base.own (key "caller") = some p := by
  have done : Runs (stageDispatch r) h (.done (c.base.own (key "caller"))) h' (.ok (some p)) :=
    (StringInstances.invoke_iff (m := .own (key "caller")) found (by
      simp [stageDispatch,ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody])).mp
      (.step run .done)
  generalize eq : c.base.own (key "caller") = v at done
  cases done
  rfl

def locale (r : Realm) (fn : ObjectId) (e : LocaleEntry) (v : Value) (args : List Value) :=
  builtinCall r fn e.code v args

theorem forbidden (s : Stages r before mid last) (clean : Inspected r before mid last)
    (web : r.browser = true → r.options.web.enabled = true) (ref : LocaleAPI) :
    ForbiddenExtensions (profile r web) {} (stageDispatch r) (trace s) last ref none (locale r) := by
  refine ⟨grammar,creation s clean,?_,fun _ _ _ _ _ _ _ => Iff.rfl,?_⟩
  · intro n o c found call seen absent
    have cleanAt : Clean (if n < 2 then none else some r.functionProto) ((trace s).heaps n) := by
      match n with
      | 0 =>
        intro i d present
        change before.objects i = some d at present
        rw [clean.empty] at present
        contradiction
      | 1 => exact clean.early
      | _+2 => exact clean.late
    obtain ⟨typed,missing⟩ := cleanAt o c found
    obtain ⟨code,tag⟩ := typed call
    have no : c.base.own (key "caller") = none := by
      match n with
      | 0 => exact (missing (by simp)).1
      | 1 => exact (missing (by simp)).1
      | _+2 => exact absent c found
    exfalso
    rcases seen with yes | ⟨h',p,inv⟩
    · rw [no] at yes
      contradiction
    · rw [own found tag inv] at no
      contradiction
  · intro stack fn c entry recv args tag realm
    simp only [profile,stageDispatch,ecmaDispatch,runtimeDispatch,tag,builtinBody,realm,
      Option.map_some,locale]

/-- Installation ends at step 2. The constant tail represents an idle
host after startup. This theorem makes no claims about user mutations. -/
theorem obligations (s : Stages r before mid last) (clean : Inspected r before mid last)
    (web : r.browser = true → r.options.web.enabled = true) (ref : LocaleAPI)
    (dates : DateHost r)
    (init : Conformance.Installation (profile r web) {} (stageDispatch r) none before last) :
    Obligations (profile r web) {} (stageDispatch r) runtimeReader before last (trace s)
      2 ref none (locale r) := by
  refine ⟨runtime_source,dates,rfl,?_,init,?_,forbidden s clean web ref⟩
  · change Runs (stageDispatch r) before (initializeHostDefinedRealm r {}) last (.ok ())
    rw [factor]
    exact Runs.bind_normal (k := fun _ => finish r) s.first s.second
  · intro o c found
    exact ⟨c,found,rfl,rfl,rfl,rfl,rfl,List.Sublist.refl _,fun _ _ k => k⟩

end Ecma262.Runtime.Installation.Trace
