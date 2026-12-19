module

public import Ecma262.Runtime.ErrorAudit.Public
public import Ecma262.Runtime.CollectionConstructors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ErrorAudit
open ReferenceRecords
open WeakConstructors (enter)
open ErrorFamilies (property initialization cause message errors)
open CollectionAbrupt (Published)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {o fn p : ObjectId} {c : Cell}
    {args : List Value} {δ : Dispatch} {k : ErrorKind} {v : Value} {e : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy


private theorem pure_test (live : Installed r h) (recv : Value) {b : Bool}
    (test : ∀ fn, slot Cell.hasErrorData (argument args 0) (enter h r fn) =
      success b (enter h r fn)) :
    TemplateAudit.Exact dispatch h (publicCall r .isError recv args) h (.boolean b) := by
  obtain ⟨fn,link⟩ := live.methods .isError
  intro z out
  rw [public_iff live link]
  have eq : operation dispatch r recv args .isError (enter h r fn) =
      success (.boolean b) (enter h r fn) := by
    funext last answer
    simp only [operation,followed,test,success]
    apply propext
    constructor
    · rintro (⟨_,_,⟨rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,eq⟩,_⟩)
      · cases eq; exact ⟨rfl,rfl⟩
      · cases eq
    · rintro ⟨rfl,rfl⟩; exact .inl ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩
  cases out with
  | ok w =>
    simp only [ArrayPublic.observe,eq,success]
    constructor
    · rintro ⟨_,⟨rfl,x⟩,rfl⟩; exact ⟨rfl,x⟩
    · rintro ⟨rfl,x⟩; exact ⟨_,⟨rfl,x⟩,rfl⟩
  | error e => simp [ArrayPublic.observe,eq,success]

theorem is_object (live : Installed r h) (seen : h.objects o = some c)
    (recv : Value) (rest : List Value) :
    TemplateAudit.Exact dispatch h (publicCall r .isError recv (.object o :: rest))
      h (.boolean c.hasErrorData) := by
  apply pure_test live
  intro fn
  have found : (enter h r fn).objects o = some c := seen
  funext z out
  change followed (objectSlot o) _ _ _ _ = _
  simp [followed,objectSlot,found,success]
  grind

theorem is_primitive (live : Installed r h) (recv : Value)
    (primitive : ∀ o, argument args 0 ≠ .object o) :
    TemplateAudit.Exact dispatch h (publicCall r .isError recv args) h (.boolean false) := by
  apply pure_test live
  intro fn
  cases eq : argument args 0 <;> try rfl
  exact absurd eq (primitive _)

/-- Neither a realm check nor a prototype walk is involved. All own
properties can be replaced and the prototype can be changed. -/
theorem changed_error (live : Installed r h) (base : Ordinary)
    (seen : h.objects o = some {errorCell p with base := base}) (recv : Value) :
    TemplateAudit.Exact dispatch h (publicCall r .isError recv [.object o])
      h (.boolean true) := is_object live seen recv []

theorem proxy (live : Installed r h) {handler target : ObjectId}
    (seen : h.objects o = some (CollectionConstructors.proxyCell target handler (errorCell p)))
    (recv : Value) : TemplateAudit.Exact dispatch h (publicCall r .isError recv [.object o])
      h (.boolean false) := is_object live seen recv []

/-- This tests the UTF-16 sequences after both coercions. A resulting
sequence without a JSString witness cannot silently become truncated. -/
def format (n m : JSString) : Units :=
  if n.val = [] then m.val else if m.val = [] then n.val else n.val ++ [58,32] ++ m.val

def render (n m : JSString) : Effect Value :=
  if n.val = [] then success (.string m)
  else if m.val = [] then success (.string n)
  else followed (TemplateAudit.concatenate (n.val ++ [58,32] ++ m.val)) fun text =>
    success (.string text)

theorem rendered (n m : JSString) :
    render n m h final out ↔
      final = h ∧ ∃ s : JSString, s.val = format n m ∧ out = .ok (.string s) := by
  unfold render format
  split
  · exact and_congr_right fun _ => ⟨fun eq => ⟨m,rfl,eq⟩,
      fun ⟨_,val,eq⟩ => (Subtype.ext val : _ = m) ▸ eq⟩
  split
  · exact and_congr_right fun _ => ⟨fun eq => ⟨n,rfl,eq⟩,
      fun ⟨_,val,eq⟩ => (Subtype.ext val : _ = n) ▸ eq⟩
  simp only [followed,TemplateAudit.concatenate,success]
  constructor
  · rintro (⟨_,_,⟨rfl,s,spec,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq; exact ⟨rfl,_,spec,rfl⟩
    · cases eq
  · rintro ⟨rfl,s,spec,rfl⟩; exact .inl ⟨_,_,⟨rfl,s,spec,rfl⟩,rfl,rfl⟩

theorem display_ok (live : Installed r h) (link : Link r h .display fn) :
    Runs dispatch h (publicCall r .display (.object o) args) final (.ok v) ↔
      ∃ mid n last m s,
        property dispatch r o (key "name") (lit "Error") (enter h r fn) mid (.ok n) ∧
        property dispatch r o (key "message") JSString.empty mid last (.ok m) ∧
        (s : JSString).val = format n m ∧ v = .string s ∧ final = {last with contexts := h.contexts} := by
  rw [public_iff live link,operation,ArrayPublic.observe,ErrorFamilies.display,
      ArgumentAudit.expectObject,followed_success]
  change (∃ last, followed _ (fun n => followed _ (render n)) _ last (.ok v) ∧ _) ↔ _
  simp only [followed_ok,rendered,Except.ok.injEq]
  constructor
  · rintro ⟨_,⟨_,_,name,_,_,msg,rfl,_,spec,val⟩,rfl⟩
    exact ⟨_,_,_,_,_,name,msg,spec,val,rfl⟩
  · rintro ⟨_,_,_,_,_,name,msg,spec,val,rfl⟩
    exact ⟨_,⟨_,_,name,_,_,msg,rfl,_,spec,val⟩,rfl⟩

theorem display_error (live : Installed r h) (link : Link r h .display fn) :
    Runs dispatch h (publicCall r .display (.object o) args) final (.error e) ↔
      ∃ mid last raw,
        (property dispatch r o (key "name") (lit "Error") (enter h r fn) mid (.error raw) ∨
         ∃ after n, property dispatch r o (key "name") (lit "Error") (enter h r fn) after (.ok n) ∧
           property dispatch r o (key "message") JSString.empty after mid (.error raw)) ∧
        Published r mid raw last e ∧ final = {last with contexts := h.contexts} := by
  rw [public_iff live link,operation,ArrayPublic.observe,ErrorFamilies.display,
      ArgumentAudit.expectObject,followed_success]
  change (∃ mid last raw, followed _ (fun n => followed _ (render n)) _ mid (.error raw)
    ∧ Published r mid raw last e ∧ _) ↔ _
  simp [followed_error,rendered]

end Ecma262.Runtime.ErrorAudit
