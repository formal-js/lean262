module

public import Ecma262.Runtime.JSONEvaluation
public import Ecma262.Runtime.Conventions

@[expose] public section

namespace Ecma262.Runtime.JSON.Records

open Grammar
variable {δ : Dispatch} {r : Realm} {h h' : Heap} {o : ObjectId}

/-- PropertyDefinitionNodes are visited left to right. Every name match
replaces the previous candidate, even if both values are SameValue. -/
def scanFields {α : Type u} (k : JSString) (fields : List (JSString × α)) (initial : Option α) :=
  fields.foldl (fun best entry => if entry.1 = k then some entry.2 else best) initial

theorem last_scan {α : Type u} (k : JSString) (fields : List (JSString × α)) (initial : Option α) :
    scanFields k fields initial = (lastDefinition fields k).or initial := by
  induction fields generalizing initial with
  | nil => rfl
  | cons pair fields ih =>
    obtain ⟨name,v⟩ := pair
    change scanFields k fields (if name = k then some v else initial) = _
    rw [ih,LiteralEvaluation.last_cons]
    cases lastDefinition fields k <;> split <;> rfl

theorem last_iff {α : Type u} {k : JSString} {v : α} {fields : List (JSString × α)} :
    lastDefinition fields k = some v ↔
      ∃ before after, fields = before ++ (k,v) :: after ∧ ∀ f ∈ after, f.1 ≠ k := by
  constructor
  · intro last
    unfold lastDefinition at last
    obtain ⟨pair,hit,rfl⟩ := Option.map_eq_some_iff.mp last
    obtain ⟨found,front,suffix,eq,unmatched⟩ := List.find?_eq_some_iff_append.mp hit
    refine ⟨suffix.reverse,front.reverse,?_,?_⟩
    · have h := congrArg List.reverse eq
      simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
        List.singleton_append] at h
      exact h.trans (by rw [← show pair.1 = k by simpa only [beq_iff_eq] using found])
    · intro f mem same
      have miss := unmatched f (List.mem_reverse.mp mem)
      simp [same] at miss
  · rintro ⟨before,after,rfl,noneAfter⟩
    have keep (xs : List (JSString × α)) (h : ∀ f ∈ xs, f.1 ≠ k) :
        scanFields k xs (some v) = some v := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        rw [List.forall_mem_cons] at h
        unfold scanFields
        rw [List.foldl_cons,ite_eq_right h.1]
        exact ih h.2
    have eq := last_scan k (before ++ (k,v) :: after) none
    rw [Option.or_none] at eq
    rw [← eq]
    unfold scanFields
    rw [List.foldl_append,List.foldl_cons,ite_eq_left rfl]
    exact keep _ noneAfter

theorem last_map {α : Type u} {β : Type v} (fields : List (JSString × α)) (f : α → β)
    (k : JSString) :
    lastDefinition (fields.map fun pair => (pair.1,f pair.2)) k =
      (lastDefinition fields k).map f := by
  induction fields with
  | nil => rfl
  | cons pair fields ih =>
    obtain ⟨name,v⟩ := pair
    rw [List.map_cons,LiteralEvaluation.last_cons,LiteralEvaluation.last_cons,ih]
    cases lastDefinition fields k <;> split <;> rfl

theorem array_program (r : Realm) (xs : List Tree) :
    createJSONParseRecord r (.array xs) = arraySnapshot r (.array xs) (xs.map (createJSONParseRecord r)) := by
  unfold createJSONParseRecord
  rw [Tree.fold]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,Tree.foldArray,ih]

theorem object_program (r : Realm) (fields : List (JSString × Tree)) :
    createJSONParseRecord r (.object fields) = objectSnapshot r (.object fields)
      (fields.map fun f => (f.1,createJSONParseRecord r f.2)) := by
  unfold createJSONParseRecord
  rw [Tree.fold]
  congr 1
  induction fields with
  | nil => rfl
  | cons pair fields ih =>
    obtain ⟨k,t⟩ := pair
    rw [List.map_cons,Tree.foldObject,ih]

theorem bind_ok {p : Program α} {f : α → Program β} :
    Runs δ h (Program.bind p f) h' (.ok y) ↔
      ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (f x) h' (.ok y) := by
  rw [Conventions.question_iff]
  exact or_iff_left (by rintro ⟨_,_,eq⟩; contradiction)

theorem impossible {x : α} (run : Runs δ h (required none) h' (.ok x)) : False := by
  cases run with | step effect _ => cases effect

def arrayLoop (tree : Tree) (name : JSString) (o : ObjectId) (i : Nat)
    (items : List Snapshot) (acc : List ParseRecord) : Program ParseRecord := do
  let mut elements := acc
  for (make,index) in items.zipIdx i do
    let k ← indexName index
    let recd ← make k (← get o (.str k))
    elements := recd :: elements
  return {node := tree,name,value := .object o,elements := elements.reverse}

theorem array_cons (tree : Tree) (name : JSString) (o : ObjectId) (i : Nat)
    (make : Snapshot) (items : List Snapshot) (acc : List ParseRecord) :
    arrayLoop tree name o i (make :: items) acc =
      Program.bind (indexName i) (fun k => Program.bind (get o (.str k)) fun v =>
        Program.bind (make k v) fun child => arrayLoop tree name o (i+1) items (child :: acc)) := by
  simp only [arrayLoop,List.zipIdx_cons,List.forIn_cons,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  rfl

def objectLoop (tree : Tree) (name : JSString) (o : ObjectId) (fields : List (JSString × Snapshot))
    (keys : List JSString) (acc : List ParseRecord) : Program ParseRecord := do
  let mut entries := acc
  for k in keys do
    let some make := lastDefinition fields k | return ← required none
    let recd ← make k (← get o (.str k))
    entries := recd :: entries
  return {node := tree,name,value := .object o,entries := entries.reverse}

theorem object_cons (tree : Tree) (name : JSString) (o : ObjectId) (fields : List (JSString × Snapshot))
    (k : JSString) (keys : List JSString) (acc : List ParseRecord)
    (found : lastDefinition fields k = some make) :
    objectLoop tree name o fields (k :: keys) acc =
      Program.bind (get o (.str k)) (fun v => Program.bind (make k v) fun child =>
        objectLoop tree name o fields keys (child :: acc)) := by
  simp only [objectLoop,List.forIn_cons,found,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  rfl

/-- Successful snapshot traversal, in index order. The heap returned by
a child is the heap for the following index conversion. -/
inductive Elements (δ : Dispatch) (r : Realm) (o : ObjectId) :
    Nat → List Tree → Heap → Heap → List ParseRecord → Prop where
  | nil : Elements δ r o i [] origin origin []
  | cons (format : Runs δ origin (indexName i) h₁ (.ok k))
      (read : Runs δ h₁ (get o (.str k)) h₂ (.ok v))
      (child : Runs δ h₂ (createJSONParseRecord r t k v) h₃ (.ok recd))
      (tail : Elements δ r o (i+1) ts h₃ final more) :
      Elements δ r o i (t :: ts) origin final (recd :: more)

/-- Object traversal uses the enumerated keys, not the original order
of the source members. Only the node selection uses source order. -/
inductive Entries (δ : Dispatch) (r : Realm) (o : ObjectId) (fields : List (JSString × Tree)) :
    List JSString → Heap → Heap → List ParseRecord → Prop where
  | nil : Entries δ r o fields [] origin origin []
  | cons (last : lastDefinition fields k = some t)
      (read : Runs δ origin (get o (.str k)) h₁ (.ok v))
      (child : Runs δ h₁ (createJSONParseRecord r t k v) h₂ (.ok recd))
      (tail : Entries δ r o fields keys h₂ final more) :
      Entries δ r o fields (k :: keys) origin final (recd :: more)

theorem array_loop_iff (tree : Tree) (name : JSString) (i : Nat) (items : List Tree)
    (acc : List ParseRecord) :
    Runs δ h (arrayLoop tree name o i (items.map (createJSONParseRecord r)) acc) h' (.ok recd) ↔
      ∃ rest, Elements δ r o i items h h' rest ∧
        recd = ⟨tree,name,.object o,acc.reverse ++ rest,[]⟩ := by
  induction items generalizing h i acc with
  | nil =>
    constructor
    · intro run
      cases run
      exact ⟨[],.nil,by rw [List.append_nil]⟩
    · rintro ⟨_,steps,rfl⟩
      cases steps
      rw [List.append_nil]
      exact .done
  | cons t ts ih =>
    rw [List.map_cons,array_cons,bind_ok]
    constructor
    · rintro ⟨h₁,k,fmt,tail⟩
      obtain ⟨h₂,v,getVal,tail⟩ := bind_ok.mp tail
      obtain ⟨h₃,entry,child,tail⟩ := bind_ok.mp tail
      obtain ⟨rest,steps,eq⟩ := (ih _ _).mp tail
      exact ⟨_,.cons fmt getVal child steps,by simpa using eq⟩
    · rintro ⟨_,steps,eq⟩
      cases steps with
      | cons fmt getVal child tail =>
        exact ⟨_,_,fmt,bind_ok.mpr ⟨_,_,getVal,bind_ok.mpr ⟨_,_,child,
          (ih _ _).mpr ⟨_,tail,by simpa using eq⟩⟩⟩⟩

theorem missing_key (tree : Tree) (name : JSString) (o : ObjectId) (fields : List (JSString × Snapshot))
    (k : JSString) (keys : List JSString) (acc : List ParseRecord)
    (absent : lastDefinition fields k = none)
    (run : Runs δ h (objectLoop tree name o fields (k :: keys) acc) h' (.ok recd)) : False := by
  simp only [objectLoop,List.forIn_cons,absent,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc] at run
  obtain ⟨_,_,bad,_⟩ := bind_ok.mp run
  exact impossible bad

theorem object_loop_iff (tree : Tree) (name : JSString) (fields : List (JSString × Tree))
    (keys : List JSString) (acc : List ParseRecord) :
    Runs δ h (objectLoop tree name o (fields.map fun f => (f.1,createJSONParseRecord r f.2)) keys acc)
      h' (.ok recd) ↔
      ∃ rest, Entries δ r o fields keys h h' rest ∧
        recd = ⟨tree,name,.object o,[],acc.reverse ++ rest⟩ := by
  induction keys generalizing h acc with
  | nil =>
    constructor
    · intro run
      cases run
      exact ⟨[],.nil,by rw [List.append_nil]⟩
    · rintro ⟨_,steps,rfl⟩
      cases steps
      rw [List.append_nil]
      exact .done
  | cons k keys ih =>
    have mapped := last_map fields (createJSONParseRecord r) k
    cases last : lastDefinition fields k with
    | none =>
      rw [last,Option.map_none] at mapped
      constructor
      · intro run; exact (missing_key _ _ _ _ _ _ _ mapped run).elim
      · rintro ⟨_,steps,_⟩
        cases steps with | cons hit _ _ _ => rw [last] at hit; contradiction
    | some t =>
      rw [last,Option.map_some] at mapped
      rw [object_cons _ _ _ _ _ _ _ mapped,bind_ok]
      constructor
      · rintro ⟨h₁,v,getVal,tail⟩
        obtain ⟨h₂,entry,child,tail⟩ := bind_ok.mp tail
        obtain ⟨rest,steps,eq⟩ := (ih _).mp tail
        exact ⟨_,.cons last getVal child steps,by simpa using eq⟩
      · rintro ⟨_,steps,eq⟩
        cases steps with
        | cons hit getVal child tail =>
          rw [last] at hit
          cases hit
          exact ⟨_,_,getVal,bind_ok.mpr ⟨_,_,child,(ih _).mpr ⟨_,tail,by simpa using eq⟩⟩⟩

theorem array_iff {xs : List Tree} :
    Runs δ h (createJSONParseRecord r (.array xs) name (.object o)) h' (.ok recd) ↔
      ∃ h₁ h₂ len elements,
        Runs δ h (isArray (.object o)) h₁ (.ok true) ∧
        Runs δ h₁ (lengthOfArrayLike r o) h₂ (.ok len) ∧
        Elements δ r o 0 xs h₂ h' elements ∧
        recd = ⟨.array xs,name,.object o,elements,[]⟩ := by
  rw [array_program]
  change Runs δ h (Program.bind (isArray (.object o)) (fun arr =>
    if arr then Program.bind (lengthOfArrayLike r o) fun _ =>
      arrayLoop (.array xs) name o 0 (xs.map (createJSONParseRecord r)) []
    else required none)) h' (.ok recd) ↔ _
  rw [bind_ok]
  constructor
  · rintro ⟨h₁,arr,check,rest⟩
    cases arr
    · exact (impossible rest).elim
    · obtain ⟨h₂,len,read,loop⟩ := bind_ok.mp rest
      obtain ⟨xs,steps,eq⟩ := (array_loop_iff _ _ _ _ _).mp loop
      exact ⟨_,_,_,_,check,read,steps,eq⟩
  · rintro ⟨_,_,_,_,check,read,steps,eq⟩
    exact ⟨_,true,check,bind_ok.mpr ⟨_,_,read,(array_loop_iff _ _ _ _ _).mpr ⟨_,steps,eq⟩⟩⟩

theorem object_iff {fields : List (JSString × Tree)} :
    Runs δ h (createJSONParseRecord r (.object fields) name (.object o)) h' (.ok recd) ↔
      ∃ h₁ h₂ keys entries,
        Runs δ h (isArray (.object o)) h₁ (.ok false) ∧
        Runs δ h₁ (ownNames r o) h₂ (.ok keys) ∧
        Entries δ r o fields keys h₂ h' entries ∧
        recd = ⟨.object fields,name,.object o,[],entries⟩ := by
  rw [object_program]
  change Runs δ h (Program.bind (isArray (.object o)) (fun arr =>
    if arr then required none
    else Program.bind (ownNames r o) fun keys =>
      objectLoop (.object fields) name o (fields.map fun f => (f.1,createJSONParseRecord r f.2)) keys []))
        h' (.ok recd) ↔ _
  rw [bind_ok]
  constructor
  · rintro ⟨h₁,arr,check,rest⟩
    cases arr
    · obtain ⟨h₂,keys,read,loop⟩ := bind_ok.mp rest
      obtain ⟨xs,steps,eq⟩ := (object_loop_iff _ _ _ _ _).mp loop
      exact ⟨_,_,_,_,check,read,steps,eq⟩
    · exact (impossible rest).elim
  · rintro ⟨_,_,_,_,check,read,steps,eq⟩
    exact ⟨_,false,check,bind_ok.mpr ⟨_,_,read,(object_loop_iff _ _ _ _ _).mpr ⟨_,steps,eq⟩⟩⟩

theorem array_value {xs : List Tree}
    (run : Runs δ h (createJSONParseRecord r (.array xs) name v) h' (.ok recd)) :
    ∃ o, v = .object o := by
  cases v <;> first | exact ⟨_,rfl⟩ | exact (impossible run).elim

theorem object_value {fields : List (JSString × Tree)}
    (run : Runs δ h (createJSONParseRecord r (.object fields) name v) h' (.ok recd)) :
    ∃ o, v = .object o := by
  cases v <;> first | exact ⟨_,rfl⟩ | exact (impossible run).elim

theorem identity (run : Runs δ h (createJSONParseRecord r tree name v) h' (.ok recd)) :
    recd.node = tree ∧ recd.name = name ∧ recd.value = v := by
  cases tree with
  | atom source value => cases run; exact ⟨rfl,rfl,rfl⟩
  | array xs =>
    obtain ⟨o,rfl⟩ := array_value run
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := array_iff.mp run
    exact ⟨rfl,rfl,rfl⟩
  | object fields =>
    obtain ⟨o,rfl⟩ := object_value run
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := object_iff.mp run
    exact ⟨rfl,rfl,rfl⟩

def keyString : Value → Program JSString
  | .string k => .done k
  | _ => required none

theorem key_loop (vs : List Value) (acc : List JSString) :
    Runs δ h (List.mapM.loop keyString vs acc) h' (.ok names) ↔
      h = h' ∧ ∃ rest, vs = rest.map Value.string ∧ names = acc.reverse ++ rest := by
  induction vs generalizing h acc with
  | nil =>
    constructor
    · intro run; cases run; exact ⟨rfl,[],rfl,by rw [List.append_nil]⟩
    · rintro ⟨rfl,rest,eq,rfl⟩
      cases rest with
      | nil => rw [List.append_nil]; exact .done
      | cons => contradiction
  | cons v vs ih =>
    rw [List.mapM.loop,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,bind_ok]
    constructor
    · rintro ⟨_,k,cast,tail⟩
      obtain ⟨rfl,rest,more,eq⟩ := (ih _).mp tail
      cases v <;> first | exact (impossible cast).elim | cases cast
      exact ⟨rfl,k :: rest,by rw [List.map_cons,more],by simpa using eq⟩
    · rintro ⟨rfl,rest,eq,rfl⟩
      cases rest with
      | nil => contradiction
      | cons k rest =>
        rw [List.map_cons] at eq
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact ⟨_,k,.done,(ih _).mpr ⟨rfl,rest,rfl,by simp⟩⟩

theorem names_iff (keys : List JSString) :
    Runs δ h (ownNames r o) h' (.ok keys) ↔
      Runs δ h (enumerableOwnProperties r o .key) h' (.ok (keys.map Value.string)) := by
  change Runs δ h (Program.bind (enumerableOwnProperties r o .key) (fun vs => vs.mapM keyString)) _ _ ↔ _
  rw [bind_ok]
  constructor
  · rintro ⟨_,vs,run,cast⟩
    obtain ⟨rfl,rest,rfl,eq⟩ := (key_loop _ []).mp cast
    subst keys
    exact run
  · intro run
    exact ⟨_,_,run,(key_loop _ []).mpr ⟨rfl,keys,rfl,rfl⟩⟩

theorem format_result (x : Number) (run :
    Runs δ h (Program.bind (Program.issue (.format x decimal)) fun repr => .done repr.val) h' (.ok k)) :
    Number.ToString x decimal k := by
  obtain ⟨_,repr,_,tail⟩ := bind_ok.mp run
  cases tail
  exact repr.property

inductive DecimalName (n : Number) (k : JSString) : Prop where
  | formatted (repr : Number.ToString n decimal k)

def IndexName (i : Nat) (k : JSString) := DecimalName (Number.ofInt i) k

theorem index_formatted {i : Nat} (run : Runs δ h (indexName i) h' (.ok k)) :
    IndexName i k := by
  unfold indexName indexKey at run
  simp only [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc] at run
  unfold IndexName
  generalize Number.ofInt i = x at run ⊢
  exact .formatted (format_result x run)

theorem Entries.order (steps : Entries δ r o fields keys h h' records) :
    records.map ParseRecord.name = keys := by
  induction steps with
  | nil => rfl
  | cons _ _ child _ ih => rw [List.map_cons,(identity child).2.1,ih]

theorem Elements.order (steps : Elements δ r o i items h h' records) :
    records.map ParseRecord.node = items := by
  induction steps with
  | nil => rfl
  | cons _ _ child _ ih => rw [List.map_cons,(identity child).1,ih]

theorem object_entries (run : Runs δ h (createJSONParseRecord r (.object fields) name (.object o))
    h' (.ok recd)) :
    ∃ h₁ h₂, Runs δ h (isArray (.object o)) h₁ (.ok false) ∧
      Runs δ h₁ (enumerableOwnProperties r o .key) h₂
        (.ok (recd.entries.map (fun s => .string s.name))) ∧
      Entries δ r o fields (recd.entries.map ParseRecord.name) h₂ h' recd.entries := by
  obtain ⟨_,_,keys,entries,check,read,steps,rfl⟩ := object_iff.mp run
  rw [← steps.order] at read steps
  exact ⟨_,_,check,by simpa [List.map_map,Function.comp_def] using (names_iff _).mp read,steps⟩

theorem array_elements (run : Runs δ h (createJSONParseRecord r (.array xs) name (.object o))
    h' (.ok recd)) :
    recd.elements.map ParseRecord.node = xs ∧ recd.elements.length = xs.length := by
  obtain ⟨_,_,_,_,_,_,steps,rfl⟩ := array_iff.mp run
  exact ⟨steps.order,by simpa using congrArg List.length steps.order⟩

def Built (δ : Dispatch) (r : Realm) (t : Tree) (recd : ParseRecord) : Prop :=
  ∃ h h', Runs δ h (createJSONParseRecord r t recd.name recd.value) h' (.ok recd)

theorem built_of (run : Runs δ h (createJSONParseRecord r tree name v) h' (.ok recd)) :
    Built δ r tree recd := by
  obtain ⟨_,key,value⟩ := identity run
  exact ⟨h,h',by rw [key,value]; exact run⟩

theorem Elements.index {i j : Nat} (steps : Elements δ r o i items h h' records)
    (found : records[j]? = some child) :
    IndexName (i+j) child.name ∧
      items[j]? = some child.node ∧ Built δ r child.node child := by
  induction steps generalizing j with
  | nil => simp at found
  | cons fmt _ run _ ih =>
    cases j with
    | zero =>
      cases found
      rw [(identity run).2.1,(identity run).1,Nat.add_zero]
      have key := index_formatted fmt
      exact ⟨key,rfl,built_of run⟩
    | succ j =>
      rw [← Nat.add_assoc, Nat.add_right_comm _ j 1]
      exact ih found

theorem Entries.member (steps : Entries δ r o fields keys h h' records) (found : child ∈ records) :
    lastDefinition fields child.name = some child.node ∧ Built δ r child.node child := by
  induction steps with
  | nil => contradiction
  | cons last _ run _ ih =>
    rcases List.mem_cons.mp found with rfl|tail
    · rw [(identity run).2.1,(identity run).1]
      exact ⟨last,built_of run⟩
    · exact ih tail

theorem array_index (run : Runs δ h (createJSONParseRecord r tree name v) h' (.ok recd))
    (found : recd.elements[i]? = some child) :
    ∃ items, tree = .array items ∧ items[i]? = some child.node ∧
      IndexName i child.name ∧ Built δ r child.node child := by
  cases tree with
  | atom => cases run; simp at found
  | object fields =>
    obtain ⟨o,rfl⟩ := object_value run
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := object_iff.mp run
    simp at found
  | array items =>
    obtain ⟨o,rfl⟩ := array_value run
    obtain ⟨_,_,_,_,_,_,steps,rfl⟩ := array_iff.mp run
    obtain ⟨fmt,atIndex,built⟩ := steps.index found
    rw [Nat.zero_add] at fmt
    exact ⟨_,rfl,atIndex,fmt,built⟩

theorem object_entry (run : Runs δ h (createJSONParseRecord r tree name v) h' (.ok recd))
    (found : recd.entries.find? (fun item => item.name == k) = some child) :
    ∃ fields, tree = .object fields ∧ lastDefinition fields k = some child.node ∧
      child.name = k ∧ Built δ r child.node child := by
  cases tree with
  | atom => cases run; contradiction
  | array items =>
    obtain ⟨o,rfl⟩ := array_value run
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := array_iff.mp run
    contradiction
  | object fields =>
    obtain ⟨o,rfl⟩ := object_value run
    obtain ⟨_,_,_,_,_,_,steps,rfl⟩ := object_iff.mp run
    have eq : child.name = k := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp found).1
    obtain ⟨last,built⟩ := steps.member (List.mem_of_find?_eq_some found)
    rw [eq] at last
    exact ⟨_,rfl,last,eq,built⟩

inductive Selector where
  | element (i : Nat)
  | property (name : JSString)

/-- The lookup operations used by the reviver for the nonempty branch
of its corresponding-record test. -/
inductive Lookup : ParseRecord → List Selector → ParseRecord → Prop where
  | here : Lookup x [] x
  | element (atIndex : x.elements[i]? = some y) (more : Lookup y rest z) :
      Lookup x (.element i :: rest) z
  | property (named : x.entries.find? (fun item => item.name == k) = some y)
      (more : Lookup y rest z) : Lookup x (.property k :: rest) z

/-- The path in the ordered source tree. The suffix condition singles
out the right occurrence even when earlier values compare equal. -/
inductive Origin : Tree → List Selector → Tree → Prop where
  | here : Origin t [] t
  | element (atIndex : items[i]? = some t) (more : Origin t rest answer) :
      Origin (.array items) (.element i :: rest) answer
  | property (final : ∀ f ∈ after, f.1 ≠ k) (more : Origin t rest answer) :
      Origin (.object (before ++ (k,t) :: after)) (.property k :: rest) answer

def select (t : Tree) : List Selector → Option Tree
  | [] => some t
  | .element i :: rest => do
    let .array items := t | none
    select (← items[i]?) rest
  | .property k :: rest => do
    let .object fields := t | none
    select (← lastDefinition fields k) rest

theorem Origin.selected (path : Origin tree selectors target) : select tree selectors = some target := by
  induction path with
  | here => rfl
  | element index _ ih => simp [select,index,ih]
  | @property after k t rest answer before unique _ ih =>
    have last : lastDefinition (before ++ (k,t) :: after) k = some t :=
      last_iff.mpr ⟨before,after,rfl,unique⟩
    simp [select,last,ih]

theorem Origin.unique (a : Origin tree selectors x) (b : Origin tree selectors y) : x = y :=
  Option.some.inj (a.selected.symm.trans b.selected)

theorem trace (path : Lookup first selectors last) (built : Built δ r tree first) :
    Origin tree selectors last.node ∧ Built δ r last.node last := by
  induction path generalizing tree with
  | here =>
    obtain ⟨_,_,run⟩ := built
    rw [(identity run).1]
    exact ⟨.here,built_of run⟩
  | element atIndex _ ih =>
    obtain ⟨_,_,run⟩ := built
    obtain ⟨_,rfl,index,_,child⟩ := array_index run atIndex
    obtain ⟨tail,leaf⟩ := ih child
    exact ⟨.element index tail,leaf⟩
  | property named _ ih =>
    obtain ⟨_,_,run⟩ := built
    obtain ⟨_,rfl,selected,_,child⟩ := object_entry run named
    obtain ⟨_,_,rfl,unique⟩ := last_iff.mp selected
    obtain ⟨tail,leaf⟩ := ih child
    exact ⟨.property unique tail,leaf⟩

/-- A primitive reached by the name/index path is a literal token in the
original ECMA-404 derivation. Property-name tokens never enter that path. -/
def Preserves (tokens : JSONText.Tokens) (tree : Tree) : Prop :=
  ∀ path s v, Origin tree path (.atom s v) → Parser.Token.literal s v ∈ tokens

theorem preserves (expr : JSONText.Expression tokens tree) : Preserves tokens tree := by
  induction expr using JSONText.Expression.rec
      (motive_2 := fun ts items _ => ∀ t ∈ items, Preserves ts t)
      (motive_3 := fun ts fields _ => ∀ p ∈ fields, Preserves ts p.2) with
  | literal =>
    intro path s v reach
    cases reach; simp
  | emptyArray =>
    intro path s v reach
    cases reach with | element index => simp at index
  | emptyObject =>
    intro path s v reach
    generalize eq : ([] : List (JSString × Tree)) = fields at reach
    cases reach with | property => simp at eq
  | array _ ih =>
    intro path s v reach
    cases reach with
    | element index tail =>
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih _ (List.mem_of_getElem? index) _ _ _ tail))
  | object _ ih =>
    intro path s v reach
    cases reach with
    | property unique tail =>
      have key := ih _ (List.mem_append_right _ List.mem_cons_self) _ _ _ tail
      exact List.mem_cons_of_mem _ (List.mem_append_left _ key)
  | first _ ih =>
    rename_i item h
    cases List.mem_singleton.mp h
    exact ih
  | more _ _ before last =>
    rename_i item h
    intro path s v reach
    rcases List.mem_append.mp h with left|right
    · exact List.mem_append_left _ (before _ left _ _ _ reach)
    · cases List.mem_singleton.mp right
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (last _ _ _ reach))
  | firstMember _ ih =>
    rename_i pair h
    intro path s v reach
    cases List.mem_singleton.mp h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih _ _ _ reach))
  | nextMember _ _ before last =>
    rename_i pair h
    intro path s v reach
    rcases List.mem_append.mp h with left|right
    · exact List.mem_append_left _ (before _ left _ _ _ reach)
    · cases List.mem_singleton.mp right
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (last _ _ _ reach))))

/-- The actual contiguous UTF-16 slice and the grammar derivation of the
primitive it spells. Quotation marks and escapes belong to the slice,
separator whitespace belongs to the surrounding input. -/
structure Source (choice : NumericText.Choice) (units : Units) (s : JSString) (v : Value) : Prop where
  slice : ∃ left right : Units, units = left ++ s.val ++ right
  literal : JSONText.Bare choice s v ∨ ∃ value, v = .string value ∧ JSONText.Quoted s value

theorem Source.extract (src : Source choice units s v) :
    ∃ start, start + s.val.length ≤ units.length ∧
      units.extract start (start + s.val.length) = s.val := by
  obtain ⟨left,right,rfl⟩ := src.slice
  exact ⟨left.length,by simp,by simp [List.append_assoc]⟩

theorem Source.encode (src : Source choice units s v) :
    ∃ left right, units = left ++ (UTF16.stringToCodePoints s).flatMap UTF16.encode ++ right := by
  simp only [UTF16.stringToCodePoints,List.flatMap_map,UTF16.scan_roundtrip]
  exact src.slice

theorem Source.prepend (left : Units) (src : Source choice units s v) :
    Source choice (left ++ units) s v := by
  obtain ⟨before,after,rfl⟩ := src.slice
  exact ⟨⟨left ++ before,after,by simp⟩,src.literal⟩

theorem source_of_token (scan : JSONText.Scan choice units tokens)
    (hit : Parser.Token.literal s v ∈ tokens) : Source choice units s v := by
  induction scan with
  | nil => contradiction
  | whitespace _ _ ih => exact (ih hit).prepend [_]
  | punctuation mark _ ih =>
    rcases List.mem_cons.mp hit with eq|rest
    · cases mark <;> contradiction
    · exact (ih rest).prepend [_]
  | string body spell _ ih =>
    rcases List.mem_cons.mp hit with eq|rest
    · cases eq
      exact ⟨⟨[],_,by rw [spell]; rfl⟩,.inr ⟨_,rfl,_,spell,body⟩⟩
    · exact (ih rest).prepend _
  | bare form _ _ ih =>
    rcases List.mem_cons.mp hit with eq|rest
    · cases eq
      exact ⟨⟨[],_,rfl⟩,.inl form⟩
    · exact (ih rest).prepend _

theorem source_of_origin (doc : Parser.document choice text = some tree)
    (origin : Origin tree path (.atom s v)) : Source choice text.val s v := by
  obtain ⟨_,scan,expr⟩ := (JSONText.document_tree _ _ _).mp doc
  exact source_of_token scan (preserves expr _ _ _ origin)

/-- A primitive snapshot can only come from a primitive source node. No
assumption of a pure or deterministic dispatch is used to infer this. -/
theorem primitive (built : Built δ r tree recd) (notObject : recd.value.kind ≠ .object) :
    ∃ s v, tree = .atom s v := by
  obtain ⟨_,_,run⟩ := built
  cases tree with
  | atom => exact ⟨_,_,rfl⟩
  | array =>
    obtain ⟨o,eq⟩ := array_value run
    rw [eq] at notObject
    contradiction
  | object =>
    obtain ⟨o,eq⟩ := object_value run
    rw [eq] at notObject
    contradiction

theorem source_at (doc : Parser.document choice text = some tree)
    (run : Runs δ h (createJSONParseRecord r tree name val) h' (.ok first))
    (path : Lookup first selectors last) (notObject : last.value.kind ≠ .object) :
    ∃ s v, last.node = .atom s v ∧ Origin tree selectors (.atom s v) ∧ Source choice text.val s v := by
  obtain ⟨origin,built⟩ := trace path (built_of run)
  obtain ⟨s,v,eq⟩ := primitive built notObject
  rw [eq] at origin
  exact ⟨s,v,eq,origin,source_of_origin doc origin⟩

/-- The precise source written to the fresh reviver context. The original
value is tested against the fresh Get before this step. -/
theorem visit_source (doc : Parser.document choice text = some tree)
    (run : Runs δ h (createJSONParseRecord r tree name val) h' (.ok first))
    (path : Lookup first selectors last) (notObject : last.value.kind ≠ .object)
    (read : Runs δ start (get holder (.str keyName)) afterGet (.ok last.value))
    (create : Runs δ afterGet (ordinaryObjectCreate (some r.objectProto)) allocated (.ok ctx)) :
    ∃ s v, Origin tree selectors (.atom s v) ∧ Source choice text.val s v ∧
      ∀ finish, Runs δ allocated (createDataPropertyOrThrow ctx (key "source") (.string s))
        finish (.ok ()) →
        Runs δ start (Revive.visit r holder keyName (some last)) finish
          (.ok (.walk ⟨holder,keyName,last.value,ctx⟩ .leaf)) := by
  obtain ⟨s,v,parsed,origin,source⟩ := source_at doc run path notObject
  refine ⟨s,v,origin,source,?_⟩
  intro finish put
  unfold Revive.visit
  apply Runs.bind_normal read
  apply Runs.bind_normal create
  have matchRecord : Revive.corresponding (some last) last.value = some last := by
    simp [Revive.corresponding,Value.sameValue]
  simp only [matchRecord,parsed]
  generalize eq : last.value = value at notObject ⊢
  cases value <;> first | contradiction | exact Runs.bind_normal put .done

theorem changed (old : ParseRecord) (v : Value) (different : old.value ≠ v) :
    Revive.corresponding (some old) v = none := by
  simp [Revive.corresponding,Value.sameValue,different]

end Ecma262.Runtime.JSON.Records
