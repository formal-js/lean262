module

public import Ecma262.Runtime.StandardConstructors.Outcomes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

private def Write (h after : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .write o c, out => after = h.set o c ∧ out = .ok ()
  | _, _, _ => True

private theorem written {cmd : Command α} {out : Outcome α} (step : Executes δ h cmd final out) :
    Write h final cmd out := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩

private theorem field (live : h.objects o = some c) (f : Cell → Cell)
    (run : Runs δ h (do write o (f (← read o)); pure o) final (.ok obj)) :
    final = h.set o (f c) ∧ obj = o := by
  cases run with
  | step get next =>
    obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.evidence get
    cases live.symm.trans found
    cases next with
    | step op tail =>
      obtain ⟨rfl,rfl⟩ := written op
      cases tail;exact ⟨rfl,rfl⟩

theorem normal_steps {p : Program α} {f : α → Program β} {v : β}
    (run : Runs δ h (Program.bind p f) final (.ok v)) :
    ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (f x) final (.ok v) := by
  rcases Conventions.question_iff.mp run with more|⟨_,_,bad⟩
  · exact more
  · contradiction

variable {args : List Value}

/-- Slot allocation and subsequent initialization are both visible in
the heap equation, in order, after any effects of prototype lookup. -/
theorem Installed.number_iff (live : Installed r h .number) :
    let dispatch := ecmaDispatch caller opts host policy
    Runs dispatch h (construct r.numberConstructor args (some nt)) final (.ok o) ↔
      ∃ first n next proto,
        Runs dispatch (inside h r .number) (numberInput r args) first (.ok n) ∧
        Runs dispatch first (getPrototypeFromConstructor r nt Realm.numberProto) next (.ok proto) ∧
        next.objects o = none ∧
        final = restore h ((next.set o (ordinaryWithSlots (some proto) ["NumberData"])).set o
          (Instances.wrapper proto (.number n))) := by
  intro dispatch
  constructor
  · intro run
    obtain ⟨_,built,rfl⟩ := active_ok.mp ((live.construct_iff args nt).mp run)
    obtain ⟨first,n,conv,boxed⟩ := normal_steps built
    obtain ⟨second,obj,made,assigned⟩ := normal_steps boxed
    obtain ⟨next,proto,parent,free,rfl⟩ := Instances.constructor_iff.mp made
    obtain ⟨rfl,rfl⟩ := field (Heap.get_set ..) (fun c =>
      {c.initializeSlots [Box.slot (.number n)] with primitive := some (.number n)}) assigned
    exact ⟨first,n,next,proto,conv,parent,free,rfl⟩
  · rintro ⟨_,_,_,_,conv,parent,free,rfl⟩
    exact (live.number conv parent free).1

theorem Installed.date_iff (live : Installed r h .date) :
    let dispatch := ecmaDispatch caller opts host policy
    Runs dispatch h (construct r.dateConstructor args (some nt)) final (.ok o) ↔
      ∃ first n next proto,
        Runs dispatch (inside h r .date) (dateInput r args) first (.ok n) ∧
        Runs dispatch first (getPrototypeFromConstructor r nt Realm.dateProto) next (.ok proto) ∧
        next.objects o = none ∧
        final = restore h ((next.set o (ordinaryWithSlots (some proto) ["DateValue"])).set o
          (Instances.dateCell proto n)) := by
  intro dispatch
  constructor
  · intro run
    obtain ⟨_,built,rfl⟩ := active_ok.mp ((live.construct_iff args nt).mp run)
    obtain ⟨first,n,conv,boxed⟩ := normal_steps built
    obtain ⟨second,obj,made,assigned⟩ := normal_steps boxed
    obtain ⟨next,proto,parent,free,rfl⟩ := Instances.constructor_iff.mp made
    obtain ⟨rfl,rfl⟩ := field (Heap.get_set ..) (fun c =>
      {c.initializeSlots ["DateValue"] with dateValue := some n}) assigned
    exact ⟨first,n,next,proto,conv,parent,free,rfl⟩
  · rintro ⟨_,_,_,_,conv,parent,free,rfl⟩
    exact (live.date conv parent free).1

theorem Installed.string_iff (live : Installed r h .string) :
    let dispatch := ecmaDispatch caller opts host policy
    Runs dispatch h (construct r.stringConstructor args (some nt)) final (.ok o) ↔
      ∃ first s next proto,
        Runs dispatch (inside h r .string) (stringInput r false args) first (.ok s) ∧
        Runs dispatch first (getPrototypeFromConstructor r nt Realm.stringProto) next (.ok proto) ∧
        next.objects o = none ∧ final = restore h (next.set o (StringInstances.initial s (some proto))) := by
  intro dispatch
  constructor
  · intro run
    obtain ⟨_,built,rfl⟩ := active_ok.mp ((live.construct_iff args nt).mp run)
    obtain ⟨first,s,conv,more⟩ := normal_steps built
    obtain ⟨next,proto,parent,made⟩ := normal_steps more
    obtain ⟨_,free,rfl,eq⟩ := (StringInstances.create_iff _ _).mp made
    cases eq
    exact ⟨first,s,next,proto,conv,parent,free,rfl⟩
  · rintro ⟨_,_,_,_,conv,parent,free,rfl⟩
    exact (live.string conv parent free).1

end Ecma262.Runtime.StandardConstructors
