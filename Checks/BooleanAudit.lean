import Ecma262.Runtime.BooleanAudit
import Checks.Constructors

namespace Checks.BooleanAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.BooleanAudit
open Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open FundamentalConstructors (booleanHeap)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- All observations concern the same explicit bootstrapped heap. Each
branch starts from that heap with an identity certified free by startup. -/
theorem startup (p : Policies) :
    let r := realm p
    ∃ a s : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a s ∧
      let h := s.heap
      let id : ObjectId := ⟨s.next⟩
      let box := booleanHeap h id r.booleanProto false
      Runs dispatch h (invokeValue r (.object r.booleanProto) (key "constructor") [.boolean true])
        h (.ok (.boolean true)) ∧
      Runs dispatch h (publicCall r .valueOf (.object r.booleanProto)) h (.ok (.boolean false)) ∧
      Runs dispatch h (publicCall r .toString (.object r.booleanProto)) h (.ok (.string (lit "false"))) ∧
      Runs dispatch h (construct r.booleanConstructor []) box (.ok id) ∧
      Runs dispatch box (invokeValue r (.object id) (key "toString")) box (.ok (.string (lit "false"))) ∧
      Runs dispatch h (invokeValue r (.boolean true) (key "valueOf"))
        (h.set id (Instances.wrapper r.booleanProto (.boolean true))) (.ok (.boolean true)) ∧
      Runs dispatch h (publicCall r .toString .null) (withError r h id)
        (.error (.thrown (.object id))) := by
  intro r
  obtain ⟨a,s,boot,_,_,_,ins⟩ := Checks.Constructors.methods p
  refine ⟨a,s,boot,?_⟩
  intro h id box
  have free : h.objects id = none := boot.free _ (Nat.le_refl _)
  obtain ⟨made,use⟩ := new_then_invoke (initial := initial) (opts := opts)
    (host := host) (policy := policy) ins free .toString [] []
  exact ⟨prototype_constructor ins _,foreign_prototype ins ins .valueOf [],
    foreign_prototype ins ins .toString [],made,use.run,
    (invoke_primitive (op := .valueOf) ins).mpr ⟨id,free,rfl,rfl⟩,
    rejection ins rfl free⟩

theorem enabled_htmlDDA (p : Policies) (on : p.web.enabled = true) (doc : ObjectId)
    (marked : p.web.hasIsHTMLDDA doc = true) :
    let r := realm p
    ∃ a s : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a s ∧
      let h := s.heap
      let id : ObjectId := ⟨s.next⟩
      let box := booleanHeap h id r.booleanProto false
      Runs dispatch h (call (.object r.booleanConstructor) .undefined [.object doc]) h
        (.ok (.boolean false)) ∧
      Runs dispatch h (construct r.booleanConstructor [.object doc]) box (.ok id) ∧
      Runs dispatch box (publicCall r .valueOf (.object id)) box (.ok (.boolean false)) ∧
      Runs dispatch box (publicCall r .toString (.object id)) box (.ok (.string (lit "false"))) := by
  intro r
  obtain ⟨a,s,boot,_,_,_,ins⟩ := Checks.Constructors.methods p
  refine ⟨a,s,boot,?_⟩
  intro h id box
  exact htmlDDA (args := []) ins (boot.free id (Nat.le_refl _)) doc on marked

/-- Coercion does not call valueOf, even when valueOf yields false. -/
theorem ordinary_false (p : Policies) (nonweb : p.web.enabled = false) :
    let r := realm p
    ∃ a s : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a s ∧
      let h := s.heap
      let id : ObjectId := ⟨s.next⟩
      let box := booleanHeap h id r.booleanProto false
      Runs dispatch h (construct r.booleanConstructor [.boolean false]) box (.ok id) ∧
      Runs dispatch box (publicCall r .valueOf (.object id)) box (.ok (.boolean false)) ∧
      Runs dispatch box (call (.object r.booleanConstructor) .undefined [.object id]) box
        (.ok (.boolean true)) := by
  intro r
  obtain ⟨a,s,boot,_,_,_,ins⟩ := Checks.Constructors.methods p
  refine ⟨a,s,boot,?_⟩
  intro h id box
  apply false_wrapper ins (boot.free id (Nat.le_refl _))
  exact fun hyp => Bool.noConfusion (nonweb.symm.trans hyp.1)

end Checks.BooleanAudit
