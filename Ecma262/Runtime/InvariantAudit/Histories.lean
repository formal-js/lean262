module

public import Ecma262.Runtime.InvariantAudit.Answers

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit
open Invariants
set_option maxRecDepth 4096

variable {P : ObjectId → Prop} {h h' : Heap} {o : ObjectId} {c : Cell} {a b : Ordinary}
  {k : Key} {p : Property} {d : Descriptor}

abbrev typed := Invocation.inDomain

def Inputs (trace : List Invocation) := ∀ i ∈ trace, typed i

def scopedStep (P : ObjectId → Prop) (step : Invocation) : Prop :=
  match step.event with
  | .answer t method _ => P t ∧ valid method ∧ Local P method

def ScopedTrace (P : ObjectId → Prop) (trace : List Invocation) :=
  ∀ i ∈ trace, scopedStep P i

structure Conforms (P : ObjectId → Prop) (δ : Dispatch) (seen : Ledger) (h : Heap)
    (trace : List Invocation) (finish : Heap) : Prop where
  check : respects δ seen trace
  recommended : recommendationsFrom seen (trace.map Invocation.event) = true
  absent : persistentAbsence δ seen trace
  live : Region P finish
  frame : ∀ t, ¬ P t → finish.objects t = h.objects t
  forward : ∀ step ∈ trace, ordinaryTransition step.before step.after
  earlier : ∀ o c k, h.objects o = some c → c.base.extensible = false → c.base.own k = none →
    ∀ later ∈ trace, missingOK o k later.event

variable {δ : Dispatch} {seen : Ledger} {r : Realm} {finish : Heap}
  {tail : List Invocation}

theorem prepend (dispatch : Implements δ) {m : Method α} {x : α} (ess : essential m = true)
    (found : h.objects o = some c) (has : hasMethod c m = true)
    (plain : Region P h) (mem : P o) (ledger : Tracked P seen h) (move : Change P h h')
    (ans : Answer h h' o c m x)
    (rest : Conforms P δ (advance seen (normal o m x)) h' tail finish) :
    Conforms P δ seen h (⟨h,h',normal o m x⟩ :: tail) finish := by
  have earlier : ∀ i u k, h.objects i = some u → u.base.extensible = false → u.base.own k = none →
      ∀ later ∈ (⟨h,h',normal o m x⟩ : Invocation) :: tail, missingOK i k later.event := by
    intro i u k live closed miss later mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact missing live closed miss found ans
    obtain ⟨v,p,pr⟩ := move.objects _ _ live
    obtain ⟨q,_,g⟩ := pr.closed closed
    exact rest.earlier _ _ _ p q (g _ miss) _ mem
  refine ⟨⟨?_,at_boundary dispatch plain mem ledger found has ans,rest.check.2⟩,?_,
      ⟨?_,rest.absent⟩,rest.live,fun t outside => (rest.frame t outside).trans (move.outside t outside),?_,earlier⟩
  · rw [List.map_cons,checkFrom,Bool.and_eq_true]
    exact ⟨classified (ledger.live found) ess ans,rest.check.1⟩
  · rw [List.map_cons,recommendationsFrom,Bool.and_eq_true]
    exact ⟨follows_suggestion seen (ledger.live found) ans,rest.recommended⟩
  · intro i k closed miss
    obtain ⟨u,live⟩ := reports_live miss.1
    exact earlier _ _ _ live ((ledger.live live).closed closed) ((absent_iff dispatch plain (ledger.closed closed) live _).mp miss)
  intro step mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact move.ordinary plain
  exact rest.forward _ mem

theorem single (dispatch : Implements δ) {step : Invocation}
    (executed : realized r δ step) (safe : scopedStep P step)
    (plain : Region P step.before) (ledger : Tracked P seen step.before)
    (rest : Region P step.after → Tracked P (advance seen step.event) step.after →
      Conforms P δ (advance seen step.event) step.after tail finish) :
    Conforms P δ seen step.before (step :: tail) finish := by
  obtain ⟨before,after,ev⟩ := step
  cases ev with
  | answer t method result =>
    obtain ⟨ess,⟨u,found,has⟩,run⟩ := executed.1
    obtain ⟨mem,valid,scope⟩ := safe
    obtain ⟨change,x,rfl,ans⟩ := exposed dispatch plain mem found valid scope run
    exact prepend dispatch ess found has plain mem ledger change ans
      (rest change.heap (ledger.advance mem found change ans))

theorem region_histories (dispatch : Implements δ) {trace : List Invocation}
    (run : Trace r δ (fun _ => False) h trace finish) (safe : ScopedTrace P trace)
    (plain : Region P h) (ledger : Tracked P seen h) : Conforms P δ seen h trace finish := by
  induction run generalizing seen with
  | nil =>
    refine ⟨⟨rfl,True.intro⟩,rfl,True.intro,plain,fun _ _ => rfl,?_,?_⟩ <;> simp
  | cons executed tail ih =>
    exact single dispatch (executed.resolve_right id) (safe _ (.head _)) plain ledger
      (fun good known => ih (fun _ mem => safe _ (.tail _ mem)) good known)

theorem table (dispatch : Implements δ) (r : Realm) (opts : ScriptSyntax.Options)
    (live : h.objects o = some c) (plain : Plain c) :
    MethodTable r opts δ h o c (fun _ => False) := by
  refine ⟨live,by simp [plain.noConstruct],?_⟩
  intro α m available
  rw [dispatch _ _ _ plain]
  have familyOrd : family c = .ordinary := by simp [family,plain.flavor,plain.array]
  have ref : ordinaryReference o c m = ordinaryBody o c m := by
    cases m <;> first | rfl | simp [ordinaryReference,plain.flavor]
  have existsBody : ∃ p, ordinaryBody o c m = some p := by
    cases m <;> first | exact ⟨_,rfl⟩ | simp [hasMethod,plain.noConstruct,plain.noCall] at available
  obtain ⟨p,eq⟩ := existsBody
  refine ⟨p,eq,False.elim,fun _ => ?_⟩
  unfold prescribed
  rw [familyOrd]
  exact ⟨p,ref.trans eq,fun _ _ => Iff.rfl⟩

theorem histories (dispatch : Implements δ) {trace : List Invocation}
    (run : Trace r δ (fun _ => False) h trace finish) (safe : Inputs trace)
    (plain : PlainHeap h) (ledger : Tracked (fun _ => True) seen h) :
    Conforms (fun _ => True) δ seen h trace finish := by
  induction run generalizing seen with
  | nil =>
    refine ⟨⟨rfl,True.intro⟩,rfl,True.intro,whole plain,fun _ _ => rfl,?_,?_⟩ <;> simp
  | @cons step tail finish executed rest ih =>
    have scope : scopedStep (fun _ => True) step := by
      have typed := safe _ (.head _)
      obtain ⟨before,after,ev⟩ := step
      cases ev with
      | answer t method result =>
        refine ⟨True.intro,valid_of_typed plain typed,?_⟩
        cases method <;> try trivial
        case setProto p => cases p <;> trivial
        case set k v recv => cases recv <;> trivial
    refine single dispatch (executed.resolve_right id) scope (whole plain) ledger ?_
    intro next recorded
    exact ih (fun _ mem => safe _ (.tail _ mem)) (fun _ _ f =>
      ⟨(next _ _ f True.intro).1,(next _ _ f True.intro).2.1⟩) recorded

/-- The common mandatory invariants over the same histories used in
essentialInvariants, with the descriptor input sort made explicit.
No finite depth or termination condition is placed on prototype chains. -/
theorem ordinary_histories (dispatch : Implements δ) (plain : PlainHeap h)
    (trace : List Invocation) (finish : Heap)
    (run : Trace r δ (fun _ => False) h trace finish) (safe : Inputs trace) :
    respects δ initial trace ∧ persistentAbsence δ initial trace ∧
    (∀ step ∈ trace, ordinaryTransition step.before step.after) ∧
    ∀ o c, finish.objects o = some c → ∀ opts, MethodTable r opts δ finish o c (fun _ => False) := by
  have ok := histories dispatch run safe plain (seen := initial) (fun _ => .inl rfl)
  exact ⟨ok.check,ok.absent,ok.forward,fun o c live opts => table dispatch r opts live
    (ok.live _ _ live True.intro).1⟩

theorem ecma_histories (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (plain : PlainHeap h) (trace : List Invocation) (finish : Heap)
    (run : Trace r (ecmaDispatch r opts host sort) (fun _ => False) h trace finish)
    (safe : Inputs trace) :
    respects (ecmaDispatch r opts host sort) initial trace ∧
      persistentAbsence (ecmaDispatch r opts host sort) initial trace :=
  let all := ordinary_histories (ecma r opts host sort) plain trace finish run safe
  ⟨all.1,all.2.1⟩



/-- Arbitrary cells outside P, including built-ins, proxies, host objects
and typed arrays, are unchanged by a history scoped to P. Neither
prototype traversal nor inherited writes can escape this region. -/
theorem ecma_region (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (region : Region P h) (trace : List Invocation) (finish : Heap)
    (run : Trace r (ecmaDispatch r opts host sort) (fun _ => False) h trace finish)
    (safe : ScopedTrace P trace) :
    Conforms P (ecmaDispatch r opts host sort) initial h trace finish ∧
    ∀ t u, P t → finish.objects t = some u →
      MethodTable r opts (ecmaDispatch r opts host sort) finish t u (fun _ => False) := by
  have ok := region_histories (ecma r opts host sort) run safe region
    (seen := initial) (fun _ => .inl rfl)
  exact ⟨ok,fun _ _ mem live => table (ecma r opts host sort) r opts live
    (ok.live _ _ live mem).1⟩

end Ecma262.Runtime.InvariantAudit
