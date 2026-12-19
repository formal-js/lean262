module

public import Ecma262.Runtime.ObjectIntegrity.Effects

@[expose] public section

namespace Ecma262.Runtime.ObjectIntegrity
open ReferenceRecords

variable {δ : Dispatch} {o : ObjectId} {level : Level} {k : Key} {ks : List Key}
  {visit : Key → Effect Bool} {h z : Heap} {e : Abrupt} {out : Outcome Bool}

/-- Every earlier step has succeeded. Each step begins with the heap
left by its predecessor, even for proxies and other exotic objects. -/
inductive Prefix (visit : Key → Effect Bool) : List Key → Heap → Heap → Prop
  | nil {h : Heap} : Prefix visit [] h h
  | cons {k : Key} {ks : List Key} {h m z : Heap} (head : visit k h m (.ok true))
      (rest : Prefix visit ks m z) : Prefix visit (k::ks) h z

def First (visit : Key → Effect Bool) (ks : List Key) (h z : Heap) (out : Outcome Bool) :=
  ∃ before k later m, ks = before ++ k :: later ∧ Prefix visit before h m ∧ visit k m z out

theorem complete :
    walk visit ks h z (.ok true) ↔ Prefix visit ks h z := by
  induction ks generalizing h with
  | nil =>
    constructor
    · rintro ⟨rfl,_⟩; exact .nil
    · intro p; cases p; exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    rw [walk,followed_ok]
    constructor
    · rintro ⟨_,(_|_),first,later⟩
      · cases later.2
      exact .cons first (ih.mp later)
    · intro p; cases p with
      | cons first rest => exact ⟨_,true,first,ih.mpr rest⟩

theorem stop (early : out ≠ .ok true) :
    walk visit ks h z out ↔ First visit ks h z out := by
  induction ks generalizing h with
  | nil => simp [walk,success,early,First]
  | cons k ks ih =>
    rw [walk]
    constructor
    · rintro (⟨m,(_|_),first,later⟩|⟨e,bad,rfl⟩)
      · obtain ⟨rfl,rfl⟩ := later
        exact ⟨[],k,ks,h,rfl,.nil,first⟩
      · obtain ⟨before,x,after,last,rfl,prior,bad⟩ := ih.mp later
        exact ⟨k::before,x,after,last,rfl,.cons first prior,bad⟩
      · exact ⟨[],k,ks,h,rfl,.nil,bad⟩
    · rintro ⟨(_|⟨x,xs⟩),j,after,last,eq,prior,bad⟩
      · cases eq; cases prior
        cases out with
        | error => exact .inr ⟨_,bad,rfl⟩
        | ok b =>
          cases b
          · exact .inl ⟨_,false,bad,rfl,rfl⟩
          · contradiction
      · simp only [List.cons_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        cases prior with
        | cons first rest => exact .inl ⟨_,true,first,ih.mpr ⟨_,_,_,_,rfl,rest,bad⟩⟩

theorem adjusted :
    change δ o level k h z (.ok true) ↔ adjust δ o level k h z (.ok ()) := by
  simp [change,followed_ok,success]
  exact ⟨by rintro ⟨⟨⟩,ok⟩; exact ok,fun ok => ⟨(),ok⟩⟩

theorem change_error :
    change δ o level k h z (.error e) ↔ adjust δ o level k h z (.error e) := by
  simp [change,followed_error,success]

theorem sealed_error :
    change δ o .sealed k h z (.error e) ↔ method δ o (.defineOwn k lock) h z (.error e) ∨
      method δ o (.defineOwn k lock) h z (.ok false) ∧ e = .fault .typeError := by
  rw [change_error,adjust,ArrayMoves.update_error]

theorem frozen_error : change δ o .frozen k h z (.error e) ↔
    method δ o (.own k) h z (.error e) ∨
      ∃ m p, method δ o (.own k) h m (.ok (some p)) ∧
        (method δ o (.defineOwn k (descriptor .frozen p)) m z (.error e) ∨
          method δ o (.defineOwn k (descriptor .frozen p)) m z (.ok false) ∧ e = .fault .typeError) := by
  rw [change_error,adjust,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨_,(_|p),read,rest⟩
    · cases rest.2
    · exact ⟨_,_,read,ArrayMoves.update_error.mp rest⟩
  · rintro ⟨_,p,read,bad⟩
    exact ⟨_,some p,read,ArrayMoves.update_error.mpr bad⟩

theorem inspected :
    inspect δ o level k h z (.ok b) ↔
      ∃ current, method δ o (.own k) h z (.ok current) ∧ b = current.all (fixed level) := by
  simp [inspect,followed_ok,success]
  exact ⟨by rintro ⟨_,p,read,rfl,b⟩; exact ⟨_,read,b⟩,by rintro ⟨p,read,b⟩; exact ⟨_,_,read,rfl,b⟩⟩

theorem inspect_error :
    inspect δ o level k h z (.error e) ↔ method δ o (.own k) h z (.error e) := by
  simp [inspect,followed_error,success]

/-- The abstract setting operation can return false only on refusal
to prevent extensions. A later refusal to define is an exception. -/
theorem refused : setLevel δ o level h z (.ok false) ↔ method δ o .prevent h z (.ok false) := by
  rw [setLevel,followed_ok]
  constructor
  · rintro ⟨_,(_|_),status,more⟩
    · obtain ⟨rfl,_⟩ := more; exact status
    · obtain ⟨_,_,_,walked⟩ := followed_ok.mp more
      obtain ⟨_,_,_,_,_,_,fail⟩ := (stop (by nofun)).mp walked
      obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp fail
      cases eq
  · exact fun no => ⟨_,false,no,rfl,rfl⟩

theorem set_ok :
    setLevel δ o level h z (.ok true) ↔
      ∃ m t ks, method δ o .prevent h m (.ok true) ∧ method δ o .ownKeys m t (.ok ks) ∧
        Prefix (change δ o level) ks t z := by
  rw [setLevel,followed_ok]
  constructor
  · rintro ⟨_,(_|_),status,more⟩
    · cases more.2
    obtain ⟨_,_,keys,walked⟩ := followed_ok.mp more
    exact ⟨_,_,_,status,keys,complete.mp walked⟩
  · rintro ⟨_,_,_,yes,keys,done⟩
    exact ⟨_,true,yes,.inl ⟨_,_,keys,complete.mpr done⟩⟩

theorem test_ok :
    testLevel δ o level h z (.ok true) ↔
      ∃ m t ks, method δ o .extensible h m (.ok false) ∧ method δ o .ownKeys m t (.ok ks) ∧
        Prefix (inspect δ o level) ks t z := by
  rw [testLevel,followed_ok]
  constructor
  · rintro ⟨_,(_|_),status,more⟩
    · obtain ⟨_,_,keys,walked⟩ := followed_ok.mp more
      exact ⟨_,_,_,status,keys,complete.mp walked⟩
    cases more.2
  · rintro ⟨_,_,_,no,keys,done⟩
    exact ⟨_,false,no,.inl ⟨_,_,keys,complete.mpr done⟩⟩

theorem test_false :
    testLevel δ o level h z (.ok false) ↔ method δ o .extensible h z (.ok true) ∨
      ∃ m t ks, method δ o .extensible h m (.ok false) ∧ method δ o .ownKeys m t (.ok ks) ∧
        First (inspect δ o level) ks t z (.ok false) := by
  rw [testLevel,followed_ok]
  constructor
  · rintro ⟨_,(_|_),status,more⟩
    · obtain ⟨_,_,keys,walked⟩ := followed_ok.mp more
      exact .inr ⟨_,_,_,status,keys,(stop (by nofun)).mp walked⟩
    obtain ⟨rfl,_⟩ := more
    exact .inl status
  · rintro (yes|⟨_,_,_,no,keys,done⟩)
    · exact ⟨_,true,yes,rfl,rfl⟩
    · exact ⟨_,false,no,.inl ⟨_,_,keys,(stop (by nofun)).mpr done⟩⟩

def Failure (δ : Dispatch) (o : ObjectId) (entry : Method Bool) (pass : Bool)
    (visit : Key → Effect Bool) (h z : Heap) (e : Abrupt) :=
  method δ o entry h z (.error e) ∨
  ∃ m, method δ o entry h m (.ok pass) ∧
    (method δ o .ownKeys m z (.error e) ∨
     ∃ t ks, method δ o .ownKeys m t (.ok ks) ∧ First visit ks t z (.error e))

theorem set_error : setLevel δ o level h z (.error e) ↔
    Failure δ o .prevent true (change δ o level) h z e := by
  simp [setLevel,followed_error,Failure,success,Bool.exists_bool,stop (by nofun : (.error e : Outcome Bool) ≠ .ok true)]

theorem test_error : testLevel δ o level h z (.error e) ↔
    Failure δ o .extensible false (inspect δ o level) h z e := by
  simp [testLevel,followed_error,Failure,success,Bool.exists_bool,stop (by nofun : (.error e : Outcome Bool) ≠ .ok true)]

end Ecma262.Runtime.ObjectIntegrity
