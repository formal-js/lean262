module

public import Ecma262.Runtime.RegExpConstructorAudit.Access

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpConstructorAudit
open ReferenceRecords RegExpPublic
open WeakConstructors (enter)
open RegExpReplaceAudit (readKey)
open SubstitutionAudit (rendered rendered_iff str)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h : Heap} {fn : ObjectId} {obj : ObjectId}
    {op : Access} {v : Value} {δ : Dispatch} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem enter_installed (ins : Installed r h) (fn : ObjectId) : Installed r (enter h r fn) :=
  ⟨ins.ctor.after rfl,ins.globalBinding,ins.forward,ins.backward,ins.prototype,ins.iterator,ins.tag,by
    intro m enabled
    obtain ⟨id,prop,code⟩ := ins.members m enabled
    exact ⟨id,prop,code.after rfl⟩,ins.missing⟩

theorem then_at {e : Effect α} {next : α → Effect β}
    (first : e h = success x h) : followed e next h = next x h := by
  funext z answer
  change ((∃ mid a, e h mid (.ok a) ∧ next a mid z answer) ∨
    ∃ err, e h z (.error err) ∧ answer = .error err) = _
  rw [first]
  exact congrFun (congrFun (congrFun (followed_success x next) h) z) answer

theorem observe_at {e : Effect α} {x : α}
    (first : e (enter h r fn) = success x (enter h r fn)) :
    observe r fn e h = success x h := by
  funext z answer
  cases answer with
  | ok a =>
    simp only [observe,first,success]
    apply propext
    constructor
    · rintro ⟨_,⟨rfl,eq⟩,rfl⟩; exact ⟨rfl,eq⟩
    · rintro ⟨rfl,eq⟩; exact ⟨_,⟨rfl,eq⟩,rfl⟩
  | error e => simp [observe,first,success]

private theorem read_of_exact
    (ok : TemplateAudit.Exact δ h (invoke obj (.get k (.object obj))) h v) :
    readKey δ obj k h = success v h := by
  unfold readKey
  rw [← run_invoke]
  exact funext fun f => funext fun out => propext (ok f out)

private theorem read_proto (ins : Installed r h)
    (step : ∀ fn, Access.effect dispatch r (.object r.regExpProto) op (enter h r fn) =
      success v (enter h r fn)) :
    readKey dispatch r.regExpProto (op.member.position r) h = success v h := by
  obtain ⟨fn,_,iff⟩ := getters (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins op
  apply read_of_exact
  intro z result
  change Runs _ _ (access r op (.object r.regExpProto)) z result ↔ _
  rw [iff,observe_at (step fn)]
  rfl

theorem bit_proto (ins : Installed r h) (flag : Flag) :
    readKey dispatch r.regExpProto (flag.member.position r) h = success .undefined h := by
  apply read_proto (op := .bit flag) ins
  intro fn
  obtain ⟨c,found,_,_,_,_,no,_,_,none⟩ := (enter_installed ins fn).prototype
  simp [Cell.regExpMatcher,none] at no
  change hasFlag _ _ _ _ = _
  rw [flag_unbranded found no (by rw [none]; rfl),beq_self_eq_true]
  rfl

theorem source_proto (ins : Installed r h) :
    readKey dispatch r.regExpProto (key "source") h = success (.string (lit "(?:)")) h := by
  apply read_proto (op := .source) ins
  intro fn
  obtain ⟨c,found,_,_,_,_,no,_,_,none⟩ := (enter_installed ins fn).prototype
  simp [Cell.regExpMatcher,none] at no
  change source _ _ _ = _
  rw [source_unbranded found no (by rw [none]; rfl),beq_self_eq_true]
  rfl

def Flag.property : Flag → JSString
  | .d => lit "hasIndices"
  | .g => lit "global"
  | .i => lit "ignoreCase"
  | .m => lit "multiline"
  | .s => lit "dotAll"
  | .u => lit "unicode"
  | .v => lit "unicodeSets"
  | .y => lit "sticky"

theorem Flag.address (flag : Flag) : flag.member.position r = .str flag.property := by
  cases flag <;> rfl

def order : List Flag := [.d,.g,.i,.m,.s,.u,.v,.y]
def Flag.row (flag : Flag) := (flag.property,flag.letter)

private theorem proto_loop (ins : Installed r h) (ns : List Flag) :
    readFlags dispatch r r.regExpProto (ns.map Flag.row) [] h =
      success (.string JSString.empty) h := by
  induction ns with
  | nil =>
    funext z answer
    apply propext
    rw [List.map_nil,readFlags,rendered_iff]
    constructor
    · rintro ⟨rfl,t,eq,rfl⟩
      cases show t = JSString.empty from Subtype.ext eq
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,_,rfl,rfl⟩
  | cons flag rest ih =>
    have step := bit_proto (initial := initial) (opts := opts) (host := host)
      (policy := policy) ins flag
    rw [Flag.address] at step
    rw [List.map_cons,Flag.row,readFlags,then_at step]
    exact ih

theorem flags_proto (ins : Installed r h) :
    readKey dispatch r.regExpProto (key "flags") h = success (.string JSString.empty) h := by
  apply read_proto (op := .flags) ins
  intro fn
  simp only [Access.effect,flags,ArgumentAudit.expectObject,followed_success]
  exact proto_loop (enter_installed ins fn) order

theorem display_proto (ins : Installed r h) :
    display dispatch r (.object r.regExpProto) h = success (.string (lit "/(?:)/")) h := by
  have a := source_proto (initial := initial) (opts := opts) (host := host) (policy := policy) ins
  have b := flags_proto (initial := initial) (opts := opts) (host := host) (policy := policy) ins
  have text (s : JSString) : str dispatch r (.string s) = success s := rfl
  simp only [display,ArgumentAudit.expectObject,followed_success,then_at a,text,then_at b]
  change rendered (lit "/(?:)/").val h = _
  rw [rendered,SubstitutionAudit.concat_value,followed_success]

theorem prototype_exact (ins : Installed r h) (args : List Value) :
    TemplateAudit.Exact dispatch h (showPattern r (.object r.regExpProto) args) h
      (.string (lit "/(?:)/")) := by
  obtain ⟨fn,link⟩ := ins.members .toString rfl
  intro last answer
  rw [display_iff ins link,observe_at (display_proto (enter_installed ins fn))]
  rfl

end Ecma262.Runtime.RegExpConstructorAudit
