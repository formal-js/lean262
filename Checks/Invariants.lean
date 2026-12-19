import Ecma262.Runtime.Invariants

namespace Checks.Essential
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Invariants

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h h' : Heap} {r : Realm} {o : ObjectId} {k : Key} {c : Cell}

theorem simple_reports (m : Method α) (x y : α)
    (live : h.objects o = some c)
    (defined : δ.body h.contexts o c m = some (.done x)) :
    reports δ h o m y ↔ x = y := by
  constructor
  · rintro ⟨_,run⟩
    cases run with
    | step cmd done =>
      cases done
      cases cmd with
      | invoke found body result =>
        rw [live] at found
        cases found
        rw [defined] at body
        cases body
        cases result
        rfl
  · rintro rfl
    exact ⟨h,.step (.invoke live defined .done) .done⟩

theorem observable_ordinary (r : Realm)
    (live : h.objects o = some c) (plain : c.flavor = .ordinary) (k : Key) :
    observableOwn (objectDispatch r) h o k ↔ (c.base.own k).isSome = true := by
  have defined : (objectDispatch r).body h.contexts o c (.own k) =
      some (.done (c.base.own k)) := by simp [objectDispatch,plain,ordinaryBody]
  unfold observableOwn
  simp only [simple_reports _ _ _ live defined,Option.isSome_iff_exists]

theorem closed_keys (r : Realm) (live : h.objects o = some c) (plain : c.flavor = .ordinary) :
    closedResult (objectDispatch r) h h o .ownKeys c.base.ownPropertyKeys := by
  intro k
  exact (ordinaryKeysDomain c.base k).trans (observable_ordinary r live plain k).symm

def keyTrace (h : Heap) (o : ObjectId) (c : Cell) : List Invocation :=
  [⟨h,h,normal o .extensible false⟩,⟨h,h,normal o .ownKeys c.base.ownPropertyKeys⟩]

theorem actual_key_trace (r : Realm)
    (live : h.objects o = some c) (plain : c.flavor = .ordinary)
    (closed : c.base.extensible = false) (nc : c.constructor = false) :
    Trace r (objectDispatch r) (fun _ => False) h (keyTrace h o c) h ∧
    respects (objectDispatch r) initial (keyTrace h o c) := by
  constructor
  · refine .cons (step := ⟨h,h,normal o .extensible false⟩)
      (.inl ⟨⟨rfl,⟨c,live,rfl⟩,Runs.expose_normal _ ?_⟩,True.intro⟩)
      (.cons (step := ⟨h,h,normal o .ownKeys c.base.ownPropertyKeys⟩)
        (.inl ⟨⟨rfl,⟨c,live,rfl⟩,Runs.expose_normal _ ?_⟩,True.intro⟩) .nil)
    · refine .step (.invoke live (body := .done false) ?_ .done) .done
      simp [objectDispatch,plain,ordinaryBody,closed]
    · refine .step (.invoke live (body := .done c.base.ownPropertyKeys) ?_ .done) .done
      simp [objectDispatch,plain,ordinaryBody]
  · constructor
    · simp [keyTrace,normal,checkFrom,accepts,initial,advance,History.accepts,
        History.normalOK,History.learn,essential,ordinaryKeysUnique]
    · simp only [keyTrace,obligations,normal,boundary]
      refine ⟨⟨⟨c,live,rfl,?_⟩,True.intro,?_⟩,⟨⟨c,live,rfl,?_⟩,True.intro,?_⟩,True.intro⟩
      · simp [nc]
      · intro _
        trivial
      · simp [nc]
      · exact fun _ => closed_keys r live plain


def plainCell (a : Ordinary) : Cell := {base := a}

theorem ordinary_table (r : Realm) (a : Ordinary)
    (live : h.objects o = some (plainCell a)) :
    MethodTable r {} basic h o (plainCell a) (fun _ => False) := by
  refine ⟨live,by simp [plainCell],?_⟩
  intro α m supported
  cases m <;> first
    | exact ⟨_,rfl,False.elim,fun _ => ⟨_,rfl,fun _ _ => Iff.rfl⟩⟩
    | contradiction

def a : ObjectId := ⟨0⟩
def b : ObjectId := ⟨1⟩
def x : Key := key "x"

def data (v : Value) (writable := false) : Observation :=
  normal a (.own x) (some ⟨.data v writable,true,false⟩)

def pair : Observation :=
  normal a (.own x) (some ⟨.accessor none none,true,false⟩)

example : check [data (.number .nan), normal a (.get x .null) (.number .nan),
    normal a (.set x (.number .nan) .null) true] = true := by rfl
example : check [data (.number .zero),normal a (.get x .null) (.number .negZero)] = false := by rfl
example : check [data .undefined true,data .null,data .null true] = false := by rfl
example : check [data .undefined true, data .null, normal a (.delete x) true] = false := by rfl
example : check [data .undefined,normal a (.defineOwn x {}) true] = true := by rfl
example : check [data .undefined,normal a (.defineOwn x {enumerable := some false}) true] =
    false := by rfl
example : check [pair,normal a (.get x .null) .null] = false := by rfl
example : check [pair,normal a (.set x .undefined .null) true] = false := by rfl
example : check [pair,normal a (.has x) false] = false := by rfl
example : check [pair,thrown a (.has x) .undefined,normal b (.has x) false] = true := by rfl
example : check [pair,normal a .ownKeys []] = false := by rfl
example : check [normal a .ownKeys [x,x]] = false := by rfl
example : check [normal a (.own x) none,normal a .prevent true,data .null] = true := by rfl
example : check [normal a .prevent true,normal a (.own x) none,data .null] = false := by rfl
example : check [normal a .extensible false,normal a .ownKeys [],
    normal a (.defineOwn x {}) true] = false := by rfl
def changedPrototype := [normal a .extensible false,normal a .getProto none,
  normal a .getProto (some b)]

example : check changedPrototype = true := by rfl
example : recommendations changedPrototype = false := by rfl
example : recommendations [normal a .getProto none,normal a .prevent true,
    normal a .getProto (some b)] = true := by rfl
example : check (changedPrototype ++ [normal a (.setProto none) true]) = false := by rfl
example : recommendations (changedPrototype ++ [normal a .getProto (some b)]) = false := by rfl

example : check [normal a .getProto none,normal a .prevent true,
    normal a .getProto (some b)] = true := by rfl
example : check [normal a .extensible false,normal a .getProto none,
    normal a (.setProto (some b)) true] = false := by rfl
example : check [normal a .prevent true,normal b .extensible true,
    normal a .extensible true] = false := by rfl
example : check [.answer a .extensible (.error (.fault .typeError))] = false := by rfl

theorem frozen_after_any_events (seen : Ledger) (v recv w : Value)
    (xs ys : List Observation) (ok : checkFrom seen
      (data v :: (xs ++ normal a (.get x recv) w :: ys)) = true) : w = v := by
  have valid := retained_observation seen a x ⟨.data v false,true,false⟩ rfl xs ys _ _ ok
  exact (Proxy.frozen_get _ _ true).mp (by simpa [respectsProperty] using valid)


theorem actual_key_absence (r : Realm) (live : h.objects o = some c)
    (plain : c.flavor = .ordinary) :
    persistentAbsence (objectDispatch r) initial (keyTrace h o c) := by
  constructor
  · intro t j closed
    contradiction
  refine ⟨?_,True.intro⟩
  intro t j _ absent later mem
  simp only [List.mem_singleton] at mem
  subst later
  change o = t → j ∉ c.base.ownPropertyKeys
  rintro rfl member
  exact absent.2 ((closed_keys r live plain j).mp member)

def arrayCell (proto : Option ObjectId) (n : Nat) : Cell :=
  {base := arrayBase proto n, flavor := .array}

theorem array_table (r : Realm) (proto : Option ObjectId) (n : Nat)
    (live : h.objects o = some (arrayCell proto n)) :
    MethodTable r {} (ecmaDispatch r) h o (arrayCell proto n) (fun _ => False) := by
  refine ⟨live,by simp [arrayCell],?_⟩
  intro α m supported
  cases m <;> first
    | exact ⟨_,rfl,False.elim,fun _ => ⟨_,rfl,fun _ _ => Iff.rfl⟩⟩
    | contradiction

theorem fixed_result (m : Method α) (x : α) (live : h.objects o = some c)
    (defined : δ.body h.contexts o c m = some (.done x)) :
    ∀ finish result, Runs δ h (invoke o m) finish result →
      finish = h ∧ result = .ok x := by
  intro finish result run
  cases run with
  | step cmd done =>
    cases done
    cases cmd with
    | invoke found body exec =>
      rw [live] at found
      cases found
      rw [defined] at body
      cases body
      cases exec
      exact ⟨rfl,rfl⟩

theorem fixed_query (p : Property) (live : h.objects o = some c)
    (defined : δ.body h.contexts o c (.own k) = some (.done (some p))) :
    fixedOwn δ h o k p :=
  ⟨.step (.invoke live defined .done) .done, fixed_result _ _ live defined⟩

def emptyStringCell (proto : Option ObjectId) : Cell :=
  {base := (Ordinary.create proto).put lengthKey
    ⟨.data (.number (Number.ofInt 0)) false,false,false⟩, flavor := .string .empty}

theorem empty_string (r : Realm) (proto : Option ObjectId)
    (live : h.objects o = some (emptyStringCell proto)) :
    stringObject (objectDispatch r) h o (emptyStringCell proto) .empty := by
  refine ⟨live,rfl,rfl,rfl,rfl,fixed_query _ live ?_,fun i => Fin.elim0 i⟩
  simp only [objectDispatch,emptyStringCell,stringBody,stringOwn,Ordinary.put,↓reduceIte]
  rfl

example : unitProperty ⟨[0xD800,0xDC00],by decide⟩ ⟨0,by decide⟩ =
    ⟨.data (.string ⟨[0xD800],by decide⟩) false,true,false⟩ := by rfl

example : unitProperty ⟨[0xD800,0xDC00],by decide⟩ ⟨1,by decide⟩ =
    ⟨.data (.string ⟨[0xDC00],by decide⟩) false,true,false⟩ := by rfl

end Checks.Essential
