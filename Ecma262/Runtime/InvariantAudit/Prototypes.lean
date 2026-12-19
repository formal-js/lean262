module

public import Ecma262.Runtime.Invariants
public import Ecma262.Runtime.Conventions

@[expose] public section

namespace Ecma262.Runtime.Invariants.Prototypes
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {sort : Option Sort.Policy}
    {h f : Heap} {o target : ObjectId} {c : Cell} {out : Outcome Bool}

def stopAt (o target : ObjectId) : Program Bool := .done (decide (o = target))

theorem routed (stack : ContextStack) (o target : ObjectId) (c : Cell) :
    let δ := ecmaDispatch r opts host sort
    (ordinaryReader host o c → δ.body stack o c (.protoCycle target) = some (protoCycle o c target)) ∧
    (¬ordinaryReader host o c → δ.body stack o c (.protoCycle target) = some (stopAt o target)) := by
  cases kind : c.flavor <;> cases flag : c.typedArray.isSome <;>
    simp only [ecmaDispatch,runtimeDispatch,objectDispatch,ordinaryReader,family,kind,flag,
      Bool.false_eq_true,ite_false,ite_true,implementation]
  all_goals first
    | exact ⟨fun _ => rfl,fun no => False.elim (no rfl)⟩
    | exact ⟨fun _ => rfl,fun no => False.elim (no trivial)⟩
    | exact ⟨fun eq => by cases eq, fun _ => rfl⟩
    | skip
  all_goals
    cases a : host.ordinaryGetPrototypeOf o <;>
      simp [Host.exoticBody,a,stopAt,protoCycle,kind] <;> try rfl
  all_goals
    by_cases eq : o = target <;> simp [Proxy.body,typedArrayBody,ordinaryBody,protoCycle,kind,eq] <;> rfl

abbrev dispatch (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) := ecmaDispatch r opts host sort

/-- The prefix includes the first exotic reader. Identity is tested
before deciding whether to traverse the object's prototype. -/
inductive Path (host : Host) (h : Heap) : Option ObjectId → List ObjectId → Prop where
  | root : Path host h none []
  | stop {id cell} (live : h.objects id = some cell)
      (overridden : ¬ordinaryReader host id cell) : Path host h (some id) [id]
  | next {id cell ids} (live : h.objects id = some cell) (reader : ordinaryReader host id cell)
      (tail : Path host h cell.base.prototype ids) : Path host h (some id) (id :: ids)

theorem path_iff : OrdinaryChain host h current ↔ ∃ ids, Path host h current ids := by
  constructor
  · intro chain
    induction chain with
    | root => exact ⟨_,.root⟩
    | boundary live no => exact ⟨_,.stop live no⟩
    | next live ok _ ih =>
      obtain ⟨_,tail⟩ := ih
      exact ⟨_,.next live ok tail⟩
  · rintro ⟨_,path⟩
    induction path with
    | root => exact .root
    | stop live no => exact .boundary live no
    | next live ok _ ih => exact .next live ok ih

def search (target : ObjectId) : Option ObjectId → Program Bool
  | none => .done false
  | some obj => invoke obj (.protoCycle target)

theorem route_iff {δ : Dispatch} {p : Program Bool} (live : h.objects o = some c)
    (chosen : δ.body h.contexts o c (.protoCycle target) = some p) :
    Runs δ h (search target (some o)) f out ↔ Runs δ h p f out := by
  rw [search,Conventions.method_iff]
  constructor
  · rintro ⟨_,_,seen,body,exec⟩
    cases Option.some.inj (seen.symm.trans live)
    cases Option.some.inj (body.symm.trans chosen)
    exact exec
  · exact fun run => ⟨_,_,live,chosen,run⟩

theorem constant {δ : Dispatch} {b : Bool} :
    Runs δ h (Program.done b) f out ↔ f = h ∧ out = .ok b := by
  constructor
  · intro run; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem walk (reader : ordinaryReader host o c) (target : ObjectId) :
    protoCycle o c target =
      if o = target then .done true else search target c.base.prototype := by
  have no : ∀ slots, c.flavor ≠ .proxy slots := by
    intro slots e
    simp [ordinaryReader,e,implementation,family] at reader
  unfold protoCycle
  by_cases eq : o = target
  · simp only [ite_eq_left eq]; rfl
  · simp only [ite_eq_right eq]
    cases kind : c.flavor
    case proxy slots => exact False.elim (no slots kind)
    all_goals cases c.base.prototype <;> rfl

theorem search_iff (path : Path host h current ids) :
    Runs (dispatch r opts host sort) h (search target current) f out ↔
      f = h ∧ out = .ok (decide (target ∈ ids)) := by
  induction path with
  | root =>
    simp only [search,List.not_mem_nil,decide_false]
    exact constant
  | @stop id cell live no =>
    rw [route_iff live ((routed (r := r) (opts := opts) (host := host)
      (sort := sort) h.contexts id target cell).2 no)]
    simp only [stopAt,List.mem_singleton,eq_comm (a := target) (b := id)]
    exact constant
  | @next id cell ids live ok _ ih =>
    rw [route_iff live ((routed (r := r) (opts := opts) (host := host)
      (sort := sort) h.contexts id target cell).1 ok),walk ok]
    by_cases eq : id = target
    · simp only [List.mem_cons,eq.symm,true_or,decide_true]
      exact constant
    · simp only [ite_eq_right eq,List.mem_cons,Ne.symm eq,false_or]
      exact ih


def update (o : ObjectId) (c : Cell) (p : Option ObjectId) : Program Bool := do
  write o {c with base := {c.base with prototype := p}}
  return true

def test (o : ObjectId) (c : Cell) (p : Option ObjectId) : Program Bool :=
  Program.bind (search o p) fun cycle => if cycle then .done false else update o c p

theorem change_eq {p : Option ObjectId} (diff : c.base.prototype ≠ p)
    (openObj : c.base.extensible = true) :
    ordinarySetPrototypeOf o c p = test o c p := by
  have ne : (!c.base.extensible) ≠ true := by simp [openObj]
  unfold ordinarySetPrototypeOf
  rw [ite_eq_right diff,ite_eq_right ne]
  cases p <;> rfl

def Effect (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .write id cell, result => f = h.set id cell ∧ result = .ok ()
  | _, _, _ => True

theorem effect {δ : Dispatch} {cmd : Command α} {res : Outcome α}
    (step : Executes δ h cmd f res) : Effect h f cmd res := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩

theorem update_iff {δ : Dispatch} (live : h.objects o = some c) :
    Runs δ h (update o c p) f out ↔
    f = h.set o {c with base := {c.base with prototype := p}} ∧ out = .ok true := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := effect cmd
      cases tail
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .step (.write live) .done

theorem test_iff (live : h.objects o = some c) (path : Path host h p ids) :
    Runs (dispatch r opts host sort) h (test o c p) f out ↔
      if o ∈ ids then f = h ∧ out = .ok false
      else f = h.set o {c with base := {c.base with prototype := p}} ∧ out = .ok true := by
  unfold test
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,_,run,rest⟩|⟨_,run,_⟩)
    · obtain ⟨rfl,eq⟩ := (search_iff path).mp run
      cases eq
      split
      next yes => simp only [decide_eq_true yes,ite_true] at rest; exact constant.mp rest
      next no => simp only [decide_eq_false no,Bool.false_eq_true,ite_false] at rest
                 exact (update_iff live).mp rest
    · have e := ((search_iff path).mp run).2
      contradiction
  · intro result
    refine .inl ⟨h,decide (o ∈ ids),(search_iff path).mpr ⟨rfl,rfl⟩,?_⟩
    split at result
    next yes => simp only [decide_eq_true yes,ite_true]; exact constant.mpr result
    next no => simp only [decide_eq_false no,Bool.false_eq_true,ite_false]
               exact (update_iff live).mpr result


/-- Only a real change to an extensible object can consult the proposed
chain. In the other two cases no premise on termination of that chain is
needed. Even for a change, the tail beyond an overriding reader is irrelevant. -/
theorem set_iff {p : Option ObjectId} (live : h.objects o = some c)
    (finite : c.base.prototype ≠ p → c.base.extensible = true → OrdinaryChain host h p) :
    Runs (dispatch r opts host sort) h (ordinarySetPrototypeOf o c p) f out ↔
      if c.base.prototype = p then f = h ∧ out = .ok true
      else if c.base.extensible then
        ∃ ids, Path host h p ids ∧
          if o ∈ ids then f = h ∧ out = .ok false
          else f = h.set o {c with base := {c.base with prototype := p}} ∧ out = .ok true
      else f = h ∧ out = .ok false := by
  split
  next same =>
    unfold ordinarySetPrototypeOf
    rw [ite_eq_left same]
    exact constant
  next diff =>
    split
    next openObj =>
      rw [change_eq diff openObj]
      constructor
      · intro run
        obtain ⟨ids,path⟩ := path_iff.mp (finite diff openObj)
        exact ⟨ids,path,(test_iff live path).mp run⟩
      · rintro ⟨_,path,effect⟩
        exact (test_iff live path).mpr effect
    next closed =>
      have no : (!c.base.extensible) = true := by simp [closed]
      unfold ordinarySetPrototypeOf
      rw [ite_eq_right diff,ite_eq_left no]
      exact constant

end Ecma262.Runtime.Invariants.Prototypes
