import Ecma262.Runtime.MathAudit

namespace Checks.MathAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.MathAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2200

variable {initial r s : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {fn err : ObjectId}
  {recv : Value} {out : Outcome Value} {src : Math.RandomStreams Nat}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem math_random_no_source (installed : Installed r h) (missing : host.random = none) :
    ¬ Runs dispatch h
      (Program.bind (get r.mathObject (key "random")) (fun f => call f recv [])) final out := by
  rw [installed.random_iff,missing]
  simp

theorem call_atan2 (installed : Installed r h) :
    ∃ f, Runs dispatch h (get r.mathObject (key "atan2")) h (.ok (.object f)) ∧
      ∀ receiver, Runs dispatch h
        (call (.object f) receiver [.number .negZero,.number .zero]) final out ↔
        final = h ∧ out = .ok (.number .negZero) := by
  obtain ⟨f,getAtan,link⟩ := installed.lookup (initial := initial) (opts := opts) (host := host)
    (policy := policy) .atan2
  exact ⟨f,getAtan,fun _ => link.result rfl⟩

theorem atan2_neg_axis (link : Linked r h .atan2 fn)
    (run : Runs dispatch h (call (.object fn) recv [.number .negZero,.number .negZero]) final out) :
    final = h ∧ ∃ n, out = .ok (.number n) ∧
      n = r.mathPolicy.approximate (.atan2 .negZero .negZero) (.multipleOfPi (-1) 1) rfl ∧
      ValueDomain.Angles.Within (.atan2 .negZero .negZero) n := by
  let a : MathInput := .atan2 .negZero .negZero
  obtain ⟨endHeap,eq⟩ := (link.result (numeric r a)).mp run
  exact ⟨endHeap,_,eq,r.mathPolicy.resolve_external a rfl,
    ValueDomain.Angles.delegated _ a (req := .multipleOfPi (-1) 1) rfl⟩

theorem negative_zero_forbidden (link : Linked r h (.unary .acos) fn) :
    ¬ Runs dispatch h (call (.object fn) recv [.number .zero]) final (.ok (.number .negZero)) := by
  let a : MathInput := .unary .acos .zero
  intro run
  have eq := (link.result (numeric r a)).mp run
  have allowed := r.mathPolicy.resolve_allowed a (req := .function .acos .zero) rfl
  rw [← Value.number.inj (Except.ok.inj eq.2)] at allowed
  exact Bool.noConfusion allowed.1

theorem hypot_converts_after_infinity (link : Linked r h .hypot fn)
    (id : SymbolId) (fresh : h.objects err = none) :
    Runs dispatch h (call (.object fn) recv [.number (.inf true),.symbol id])
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  link.typeError (final := WeakConstructors.enter h r fn) .done fresh

theorem hypot_infinite_after_nan (link : Linked r h .hypot fn) :
    Runs dispatch h (call (.object fn) recv [.number .nan,.number (.inf true)]) final out ↔
    final = h ∧ out = .ok (.number (.inf false)) := link.result rfl

theorem public_hypot (installed : Installed r h) :
    Runs dispatch h (Program.bind (get r.mathObject (key "hypot"))
      (fun f => call f recv [.number .nan,.number (.inf true)])) final out ↔
    final = h ∧ out = .ok (.number (.inf false)) := by
  obtain ⟨fn,found,link⟩ := installed.select (initial := initial) (opts := opts)
    (host := host) (policy := policy) .hypot
  exact found.bind_iff.trans (hypot_infinite_after_nan link)

theorem signed_zero (link : Linked r h .min fn) :
    Runs dispatch h (call (.object fn) recv [.number .zero,.number .negZero]) final out ↔
    final = h ∧ out = .ok (.number .negZero) := link.result rfl

theorem nan_to_negative_zero (link : Linked r h .pow fn) :
    Runs dispatch h (call (.object fn) recv [.number .nan,.number .negZero]) final out ↔
    final = h ∧ out = .ok (.number .one) := link.result rfl

theorem no_numeric_tolerance (p : MathPolicy) (n : Number) :
    ∃ q : MathPolicy, q.resolve (.unary .exp .one) = n ∧
      ∀ b, b ≠ .unary .exp .one → q.resolve b = p.resolve b :=
  (possible p _ _).mpr (.inr ⟨.function .exp .one,rfl,True.intro⟩)

/-- Range and distinctness alone give no upper bound on how many samples
two realms may share. This construction only witnesses those two
predicates. It does not certify approximate uniformity. -/
def delayed (base : Math.RandomStreams Nat) (n : Nat) : Math.RandomStreams Nat where
  stream := fun k i => if i < n then .zero else base.stream k (i-n)
  range := by
    intro k i
    split
    · exact ⟨rfl,rfl⟩
    · exact base.range _ _
  distinct := by
    intro a b ne
    obtain ⟨i,diff⟩ := base.distinct a b ne
    refine ⟨i+n,?_⟩
    simpa only [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left n i)),Nat.add_sub_cancel]
      using diff

theorem delayed_equal (base : Math.RandomStreams Nat) (n a b : Nat) :
    samples (delayed base n) a 0 n = samples (delayed base n) b 0 n := by
  suffices work : ∀ start m, start + m ≤ n → samples (delayed base n) a start m =
      samples (delayed base n) b start m from work _ _ (by omega)
  intro start m
  induction m generalizing start with
  | zero => intros; rfl
  | succ m ih =>
    intro le
    rw [samples,samples,ih (start+1) (by omega)]
    simp only [delayed,ite_eq_left (show start < n by omega)]

theorem other_counter (link : Random r h fn) (ne : s.identity ≠ r.identity)
    (run : Runs dispatch h (call (.object fn) recv args) final out) :
    final.randomCounts s.identity = h.randomCounts s.identity := by
  obtain ⟨_,_,rfl,_⟩ := link.call_iff.mp run
  exact ite_eq_right ne

end Checks.MathAudit
