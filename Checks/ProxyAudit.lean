import Ecma262.Runtime.ProxyAudit
import Checks.Constructors

namespace Checks.ProxyAudit
open Ecma262 Runtime RealmLayout RealmStages
open Runtime.ProxyAudit Runtime.ProxyAudit.Observation
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The same successful default initialization that supplies the standard
constructors admits the eleven-event trace violating the post-state
normal observability interpretation of the own-key invariant.
No assumption about the host policies or the results of traps is used. -/
theorem default_counterexample (p : Policies) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      Installed r b.heap ∧ ¬Invariants.essentialInvariants r (ecmaDispatch r opts host policy) b.heap := by
  intro r
  obtain ⟨a,b,boot,_,_,fundamental,rest⟩ := Constructors.initialized p
  have proxy : Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  have fresh : Fresh b.heap ⟨b.next⟩ ⟨b.next+1⟩ ⟨b.next+2⟩ :=
    ⟨boot.free _ (Nat.le_refl _),boot.free _ (by dsimp; omega),
      boot.free _ (by dsimp; omega),by simp,by simp,by simp⟩
  exact ⟨_,_,boot,proxy,from_realm proxy (fundamental .object) fresh⟩

variable {r : Realm} {h : Heap} {t u p f o : ObjectId} {cell hooks : Cell}

example (installed : Installed r h) (fresh : h.objects p = none) :
    Runs (ecmaDispatch r) h
      (invokeValue r (.object r.proxyConstructor) (key "revocable") [.object t])
      (h.set p (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object p))) :=
  installed.reject_revocable fresh (.inr (by change Kind.undefined ≠ Kind.object; decide))

example (installed : Installed r h) (found : h.objects t = some cell)
    (handler : h.objects u = some hooks) (fresh : Fresh h p f o) (recv : Value)
    (args : List Value) :
    let d := ecmaDispatch r
    let before := result h r t u cell p f o
    let after := revoked h r t u cell p f o
    Runs d h (invokeValue r (.object r.proxyConstructor) (key "revocable")
        [.object t,.object u]) before (.ok (.object o)) ∧
    Runs d before (get o (key "revoke")) before (.ok (.object f)) ∧
    Runs d before (call (.object f) recv args) after (.ok .undefined) ∧
    Runs d after (call (.object f) .undefined []) after (.ok .undefined) ∧
    Runs d after (get p (key "x")) after (.error (.fault .typeError)) := by
  obtain ⟨created,_,_,fn,one,two,_,_,_,_,_,_,fault⟩ :=
    installed.lifecycle (initial := r) (opts := {}) (host := {}) (policy := none)
      found handler fresh []
  exact ⟨created,fn.run,(one _ _).run,(two _ _).run,
    (fault (.get (key "x") (.object p)) rfl _ _).mpr ⟨rfl,rfl⟩⟩

example (p : Property) (ext : Bool) (v : Value)
    (locked : p.configurable = false) (writable : p.fields = .data v true) :
    permits ext (some p) ⟨.data none (some false),none,none⟩ = false := by
  have bad := (freeze_iff p ⟨.data none (some false),none,none⟩).mpr
    ⟨locked,⟨v,writable⟩,none,rfl⟩
  simp [permits,bad]

end Checks.ProxyAudit
