module

public import Ecma262.Runtime.InvariantAudit.AccessorDispatch

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Accessors
open Invariants
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {δ : Dispatch} {h mid f : Heap} {P : ObjectId → Prop}
  {o t : ObjectId} {c : Cell} {a b : Ordinary} {r : Realm}
  {k : Key} {p : Property} {d : Descriptor} {recv v : Value}
  {g s : Accessor} {e z : Bool} {seen : Ledger}

variable {m : Method α} {x : α} {history : Invariants.History}

/-- A learned non-configurable descriptor cannot have changed to a
different getter or setter between the observation and the lookup. -/
theorem Path.locked (path : Path h k g s o) (found : h.objects o = some c)
    (rec : Records history c.base) (old : (k,p) ∈ history.stable) :
    p.fields = .accessor g s := by
  obtain ⟨fixed,q,present,allow⟩ := rec.stable _ _ old
  have accessor := path.hit found present
  rcases (InvariantAudit.locked fixed allow).2 with ⟨_,data⟩|rfl
  · simp [Descriptor.allowed,data,accessor,fixed] at allow
  exact accessor

theorem Answered.valid (answer : Answered h f o c m x)
    (found : h.objects o = some c) (rec : Records history c.base)
    (old : (k,p) ∈ history.stable) : respectsProperty k p m x = true := by
  cases answer with
  | plain a => exact property rec old a
  | @getter j recv val i setter path =>
    by_cases eq : j = k
    · subst j
      obtain ⟨fields,e,b⟩ := p
      have shape := path.locked found rec old
      cases shape
      cases b <;> simp [respectsProperty,Proxy.validGet]
    simp [respectsProperty,eq]
  | @setter j recv val i getter path =>
    by_cases eq : j = k
    · subst j
      obtain ⟨fields,e,b⟩ := p
      have shape := path.locked found rec old
      cases shape
      cases b <;> simp [respectsProperty,Proxy.validSet]
    simp [respectsProperty,eq]

theorem Answered.accepts (answer : Answered h f o c m x)
    (found : h.objects o = some c) (rec : Records history c.base)
    (ess : essential m = true) : history.accepts m (.ok x) = true := by
  have ok : history.normalOK m x = true := by
    cases answer with
    | plain a => exact normal_ok rec a
    | _ => rfl
  simp only [History.accepts,ess,ok,Bool.true_and,List.all_eq_true]
  rintro ⟨k,p⟩ old
  exact answer.valid found rec old

theorem Answered.update (answer : Answered h f o c m x)
    (moves : Effects h f) (mem : P o) (found : h.objects o = some c)
    (ledger : Tracked P seen h) :
    Tracked P (advance seen (normal o m x)) f := by
  cases answer with
  | plain ok => exact moves.learn mem found ledger ok
  | getter | setter =>
    have same := moves.carry ledger
    intro t
    by_cases eq : t = o
    · subst t
      simp only [normal,advance,↓reduceIte,History.learn]
      exact same _
    rw [normal,skip_other _ _ _ eq]
    exact same _

theorem own (dispatch : Implements δ) (found : h.objects o = some c)
    (plain : Plain c) (p : Option Property) :
    reports δ h o (.own k) p ↔ c.base.own k = p := by
  unfold reports
  simp only [run_body (m := .own k) (prog := .done (c.base.own k)) dispatch found plain rfl]
  constructor
  · rintro ⟨_,run⟩
    cases run
    rfl
  · rintro rfl
    exact ⟨_,.done⟩

theorem Answered.boundary (answer : Answered h f o c m x) (dispatch : Implements δ)
    (ok : Live P h) (mem : P o) (found : h.objects o = some c)
    (ledger : Tracked P seen h) (has : hasMethod c m = true) :
    Invariants.boundary δ seen ⟨h,f,normal o m x⟩ := by
  obtain ⟨plain,complete⟩ := ok.atCell mem found
  refine ⟨⟨c,found,has,fun yes => (Bool.false_ne_true (plain.noConstruct.symm.trans yes)).elim⟩,?_,?_⟩
  · cases answer with
    | getter | setter => trivial
    | plain a =>
      cases m <;> try trivial
      case own j =>
        obtain ⟨rfl,rfl⟩ := a
        cases eq : c.base.own j with
        | none => trivial
        | some p => exact complete _ _ eq
  · intro closed
    have fixed := (ledger.live found).closed closed
    cases answer with
    | getter | setter => trivial
    | plain a =>
      cases m <;> try trivial
      case setProto =>
        cases x
        · trivial
        intro p seen
        obtain ⟨_,run⟩ := seen
        rw [run_body (prog := .done c.base.prototype) dispatch found plain rfl] at run
        cases run
        exact a fixed rfl
      case defineOwn j desc =>
        cases x
        · trivial
        intro missing
        have miss := (own dispatch found plain none).mp missing.1
        exact Bool.noConfusion (a.trans (no_define fixed miss desc))
      case ownKeys =>
        obtain ⟨rfl,rfl⟩ := a
        intro j
        simp only [ordinaryKeysDomain,observableOwn,own dispatch found plain,
          Option.isSome_iff_exists]


def Scope (P : ObjectId → Prop) (δ : Dispatch) (i : Invocation) : Prop :=
  match i.event with
  | .answer o m _ => P o ∧ Covered δ i.before o m

structure Checked (P : ObjectId → Prop) (δ : Dispatch) (seen : Ledger) (i : Invocation) :
    Prop where
  move : Effects i.before i.after
  legal : accepts seen i.event = true
  rule : boundary δ seen i
  next : Tracked P (advance seen i.event) i.after
  advice : suggested seen i.event = true
  excluded : ∀ t u j, i.before.objects t = some u → u.base.extensible = false →
      u.base.own j = none → missingOK t j i.event

theorem checked (dispatch : Implements δ) {i : Invocation} (ran : realized r δ i)
    (localOK : Scope P δ i) (ok : Live P i.before) (ledger : Tracked P seen i.before) :
    Checked P δ seen i := by
  obtain ⟨before,after,event⟩ := i
  cases event with
  | answer target method out =>
    obtain ⟨⟨ess,⟨u,found,has⟩,run⟩,typed⟩ := ran
    obtain ⟨mem,scope⟩ := localOK
    have plain := (ok.atCell mem found).1
    obtain ⟨move,result⟩ := expose dispatch found plain scope typed run
    rcases result with ⟨x,rfl,a⟩|⟨v,rfl⟩
    · refine ⟨move,a.accepts found (ledger.live found) ess,
        a.boundary dispatch ok mem found ledger has,a.update move mem found ledger,?_,?_⟩
      · cases a with
        | plain ans => exact follows_suggestion seen (ledger.live found) ans
        | _ => rfl
      · intro t w j live closed miss
        cases a with
        | plain ans => exact missing live closed miss found ans
        | _ => trivial
    · refine ⟨move,?_,⟨⟨u,found,has,?_⟩,True.intro⟩,move.carry ledger,?_,?_⟩
      · exact show (seen target).accepts method (.error (.thrown v)) = true by
          simp [History.accepts,ess]
      · simp [plain.noConstruct]
      · cases method <;> rfl
      · intro t w j live closed miss
        cases method <;> trivial


end Ecma262.Runtime.InvariantAudit.Accessors
