module

public import Ecma262.Runtime.RegExpConstructorAudit.Initialize
public import Ecma262.Runtime.DateAudit.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpConstructorAudit
open ReferenceRecords
open ArgumentAudit (expectObject run_object_required)
open RegExpReplaceAudit (readKey)
open SubstitutionAudit (rendered rendered_iff)
open DateAudit (extract run_extract extracted)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {recv : Value}
  {h f : Heap} {unit : Unit16} {out : Outcome Value} {c : Cell}

def hasFlag (r : Realm) (recv : Value) (unit : Unit16) : Effect Value :=
  followed (expectObject recv) fun o =>
  followed (objectSlot o) fun cell =>
  if cell.regExp.isSome || cell.undefinedSlots.contains "OriginalFlags" then
    followed (extract cell.regExp) fun slots =>
      success (.boolean (slots.flags.val.contains unit))
  else if o == r.regExpProto then success .undefined else failure .typeError

theorem run_hasFlag :
    run δ (regExpHasFlag r recv unit) = hasFlag r recv unit := by
  simp only [regExpHasFlag,hasFlag,Bind.bind,pure,run_bind,run_object_required,run_read,
    run_if,run_extract,run_done,run_raise]

theorem object_at {p : Cell → Effect α} (found : h.objects obj = some c) :
    followed (objectSlot obj) p h = p c h := by
  funext z answer
  apply propext
  constructor
  · rintro (⟨_,_,⟨_,seen,rfl,eq⟩,rest⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · rw [found] at seen; cases seen; cases eq; exact rest
    · contradiction
  · exact fun ok => .inl ⟨_,c,⟨_,found,rfl,rfl⟩,ok⟩

theorem flag_saved {slots : RegExp.Slots} (found : h.objects obj = some c)
    (saved : c.regExp = some slots) :
    hasFlag r (.object obj) unit h = success (.boolean (slots.flags.val.contains unit)) h := by
  simp only [hasFlag,expectObject,followed_success,object_at found,saved,Option.isSome_some,
    Bool.true_or,ite_true]
  funext z answer
  simp [extracted]

theorem flag_unbranded (found : h.objects obj = some c) (empty : c.regExp = none)
    (no : c.undefinedSlots.contains "OriginalFlags" = false) :
    hasFlag r (.object obj) unit h =
      (if obj == r.regExpProto then success .undefined else failure .typeError) h := by
  simp only [hasFlag,expectObject,followed_success,object_at found,empty,no]
  rfl

def readFlags (δ : Dispatch) (r : Realm) (obj : ObjectId) :
    List (JSString × Unit16) → Units → Effect Value
  | [], acc => rendered acc
  | (name,u) :: ns, acc =>
    followed (readKey δ obj (.str name)) fun v =>
      readFlags δ r obj ns (if v.toBoolean r.options.web then acc ++ [u] else acc)

/-- The public flags read order differs from the declaration order on the
prototype. It does not depend on a RegExp brand or a valid combination of
flags, and the result need not itself be accepted by RegExpInitialize. -/
def flags (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  followed (expectObject recv) fun obj =>
    readFlags δ r obj [(lit "hasIndices",100),(lit "global",103),(lit "ignoreCase",105),
      (lit "multiline",109),(lit "dotAll",115),(lit "unicode",117),(lit "unicodeSets",118),
      (lit "sticky",121)] []

private def loop (r : Realm) (obj : ObjectId) (entries : List (JSString × Unit16)) (rev : Units) :
    Program Value := do
  let mut units := rev
  for (name,unit) in entries do
    if (← get obj (.str name)).toBoolean r.options.web then units := unit :: units
  return .string (← buildString units.reverse)

private theorem run_loop (ns : List (JSString × Unit16)) (rev : Units) :
    run δ (loop r obj ns rev) = readFlags δ r obj ns rev.reverse := by
  induction ns generalizing rev with
  | nil =>
    simp only [loop,List.forIn_nil,Bind.bind,pure,run_bind,run_done,TemplateAudit.joined,
      followed_success,readFlags,rendered]
  | cons head rest ih =>
    obtain ⟨name,u⟩ := head
    simp only [loop,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,run_bind,Runtime.get,
      run_invoke,readFlags,readKey]
    apply congrArg (followed _)
    funext v
    split
    · simpa only [loop,Bind.bind,pure,Runtime.get,run_bind,run_done,followed_success,
        List.reverse_cons] using ih (u :: rev)
    · simpa only [loop,Bind.bind,pure,Runtime.get,run_bind,run_done,followed_success] using ih rev

theorem run_flags : run δ (regExpFlags r recv) = flags δ r recv := by
  change run _ (Program.bind (requireObject recv) (fun o => loop r o flagGetters [])) = _
  rw [run_bind,run_object_required]
  exact congrArg (followed _) (funext (fun o => run_loop (δ := δ) (r := r) (obj := o) flagGetters []))

/-- The getter calls made before some boundary in the list. The empty
sequence changes neither the heap nor the output. -/
inductive Reads (δ : Dispatch) (r : Realm) (obj : ObjectId) :
    List (JSString × Unit16) → Heap → Heap → Units → Prop
  | empty {h : Heap} : Reads δ r obj [] h h []
  | next {h mid f : Heap} {ns : List (JSString × Unit16)} {us : Units} {name : JSString} {u : Unit16} {v : Value}
      (first : readKey δ obj (.str name) h mid (.ok v))
      (rest : Reads δ r obj ns mid f us) :
      Reads δ r obj ((name,u) :: ns) h f
        ((if v.toBoolean r.options.web then [u] else []) ++ us)

theorem Reads.order {ns : List (JSString × Unit16)} {us : Units}
    (seen : Reads δ r obj ns h f us) : us.Sublist (ns.map Prod.snd) := by
  induction seen with
  | empty => exact .slnil
  | @next _ _ _ _ _ _ u v _ _ ih =>
    rw [List.map_cons]
    split
    · exact .cons_cons u ih
    · exact .cons u ih

theorem reads_ok (ns : List (JSString × Unit16)) (acc : Units) (v : Value) :
    readFlags δ r obj ns acc h f (.ok v) ↔
    ∃ t : JSString, ∃ us, Reads δ r obj ns h f us ∧ t.val = acc ++ us ∧ v = .string t := by
  induction ns generalizing acc h with
  | nil =>
    rw [readFlags,rendered_iff]
    constructor
    · rintro ⟨rfl,t,eq,e⟩; cases e
      exact ⟨t,[],.empty,by simp [eq],rfl⟩
    · rintro ⟨t,us,seen,eq,rfl⟩; cases seen
      exact ⟨rfl,t,by simpa using eq,rfl⟩
  | cons head ns ih =>
    obtain ⟨name,u⟩ := head
    rw [readFlags,followed_ok]
    constructor
    · rintro ⟨mid,read,first,rest⟩
      obtain ⟨t,us,seen,eq,rfl⟩ := (ih _).mp rest
      exact ⟨t,_,.next first seen,by split at * <;> simp_all,rfl⟩
    · rintro ⟨t,us,seen,eq,rfl⟩
      cases seen with
      | next first tail =>
        refine ⟨_,_,first,(ih _).mpr ⟨t,_,tail,?_,rfl⟩⟩
        split at * <;> simp_all

theorem reads_error (ns : List (JSString × Unit16)) (acc : Units) (err : Abrupt) :
    readFlags δ r obj ns acc h f (.error err) ↔
    ∃ prior name u later mid us, ns = prior ++ (name,u) :: later ∧
      Reads δ r obj prior h mid us ∧ readKey δ obj (.str name) mid f (.error err) := by
  induction ns generalizing acc h with
  | nil =>
    simp only [readFlags,rendered_iff]
    constructor
    · rintro ⟨_,_,_,eq⟩; contradiction
    · rintro ⟨prior,_,_,_,_,_,eq,_⟩; cases prior <;> contradiction
  | cons head ns ih =>
    obtain ⟨name,u⟩ := head
    rw [readFlags,followed_error]
    constructor
    · rintro (bad | ⟨_,_,first,rest⟩)
      · exact ⟨[],name,u,ns,_,[],rfl,.empty,bad⟩
      · obtain ⟨prior,a,b,later,mid,_,rfl,trace,err⟩ := (ih _).mp rest
        exact ⟨(name,u)::prior,a,b,later,mid,_,rfl,.next first trace,err⟩
    · rintro ⟨prior,a,b,later,mid,_,eq,trace,bad⟩
      cases prior with
      | nil => cases eq; cases trace; exact .inl bad
      | cons next prior =>
        cases eq
        cases trace with
        | next first tail => exact .inr ⟨_,_,first,(ih _).mpr ⟨_,_,_,_,_,_,rfl,tail,bad⟩⟩

theorem flags_order (good : flags δ r (.object obj) h f (.ok v)) :
    ∃ t : JSString, v = .string t ∧ t.val.Sublist [100,103,105,109,115,117,118,121] := by
  simp only [flags,expectObject,followed_success] at good
  obtain ⟨t,us,seen,eq,rfl⟩ := (reads_ok _ _ _).mp good
  exact ⟨t,rfl,by rw [eq]; exact seen.order⟩

end Ecma262.Runtime.RegExpConstructorAudit
