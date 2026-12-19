module

public import Ecma262.Runtime.InvariantAudit.Ledger

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit
open Invariants
set_option maxRecDepth 4096

variable {P : ObjectId → Prop} {h h' : Heap} {o : ObjectId} {c : Cell} {a b : Ordinary}
  {k : Key} {p : Property} {d : Descriptor}

variable {s : History} {m : Method α} {x : α} {q : Property}

theorem locked (frozen : p.configurable = false) (allowed : Descriptor.allowed p q = true) :
    q.configurable = false ∧
      ((∃ v, p.fields = .data v true) ∨ q = p) := by
  obtain ⟨u,e,b⟩ := p
  obtain ⟨v,f,c⟩ := q
  cases b <;> try contradiction
  cases u with
  | data z w =>
    cases w <;> cases v <;> simp [Descriptor.allowed,Value.sameValue] at allowed ⊢
    · obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := allowed
      simp
    exact allowed.1
  | accessor g t =>
    cases v <;> simp [Descriptor.allowed] at allowed ⊢
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := allowed
    simp

theorem permitted (frozen : p.configurable = false) (allowed : Descriptor.allowed p q = true)
    (found : a.own k = some q) (yes : (a.defineOwnProperty k d).1 = true) :
    definitionPermitted p d = true := by
  rcases (locked frozen allowed).2 with ⟨v,eq⟩|rfl
  · simp [definitionPermitted,eq]
  simp only [Ordinary.defineOwnProperty,found,Descriptor.validate] at yes
  by_cases can : Descriptor.allowed q (d.merge q) = true
  ·
    rcases (locked frozen can).2 with ⟨v,eq⟩|eq
    · simp [definitionPermitted,eq]
    unfold definitionPermitted
    split <;> simp [eq]
  simp [can] at yes

theorem get_valid (frozen : p.configurable = false) (allowed : Descriptor.allowed p q = true) :
    Proxy.validGet (match q.fields with | .data v _ => v | .accessor .. => .undefined)
      (some p) = true := by
  rcases (locked frozen allowed).2 with ⟨v,eq⟩|rfl
  · obtain ⟨fields,e,b⟩ := p
    cases eq
    cases b <;> rfl
  obtain ⟨fields,e,b⟩ := q
  cases fields with
  | data v w => cases b <;> cases w <;> simp [Proxy.validGet,Value.sameValue]
  | accessor g s => cases b <;> cases g <;> rfl

theorem set_valid (frozen : p.configurable = false) (allowed : Descriptor.allowed p q = true)
    (w : match q.fields with | .data _ true => True | _ => true = false) (v : Value) :
    Proxy.validSet v (some p) = true := by
  rcases (locked frozen allowed).2 with ⟨x,eq⟩|rfl
  · obtain ⟨fields,e,b⟩ := p
    cases eq
    cases b <;> rfl
  obtain ⟨fields,e,b⟩ := q
  cases fields with
  | data x bit => cases bit <;> first | contradiction | cases b <;> rfl
  | accessor => contradiction

theorem property (rec : Records s c.base) (old : (k,p) ∈ s.stable)
    (ans : Answer h h' o c m x) : respectsProperty k p m x = true := by
  obtain ⟨frozen,q,found,allow⟩ := rec.stable _ _ old
  cases m <;> try rfl
  case own j =>
    by_cases e : j = k
    · subst j;simp [respectsProperty,ans.2,found,allow]
    simp [respectsProperty,e]
  case defineOwn j d =>
    simp only [Answer] at ans
    by_cases e : j = k
    · subst j
      simp only [respectsProperty,ans]
      cases run : (c.base.defineOwnProperty k d).1
      · simp
      simp [permitted frozen allow found run]
    simp [respectsProperty,e]
  case has j =>
    by_cases e : j = k
    · subst j;simp [respectsProperty,ans _ found]
    simp [respectsProperty,e]
  case get j recv =>
    by_cases e : j = k
    · subst j;simp [respectsProperty,ans _ found];exact get_valid frozen allow
    simp [respectsProperty,e]
  case set j v recv =>
    by_cases e : j = k
    · subst j
      cases x
      · simp [respectsProperty]
      simp [respectsProperty,set_valid frozen allow (ans _ found) v]
    simp [respectsProperty,e]
  case delete j =>
    by_cases e : j = k
    · subst j
      simp only [Answer] at ans
      simp [respectsProperty,ans,Ordinary.delete,found,(locked frozen allow).1]
    simp [respectsProperty,e]
  case ownKeys =>
    have e := (ordinaryKeysDomain c.base k).mpr (by rw [found];rfl)
    simp [respectsProperty,ans.2,e]

theorem no_define (closed : a.extensible = false) (miss : a.own k = none) (d : Descriptor) :
    (a.defineOwnProperty k d).1 = false := by
  simp [Ordinary.defineOwnProperty,Descriptor.validate,miss,closed]

theorem follows_suggestion (seen : Ledger) (rec : Records (seen o) c.base)
    (ans : Answer h h' o c m x) : suggested seen (normal o m x) = true := by
  cases m <;> try rfl
  case getProto =>
    simp only [normal,suggested,Option.all_eq_true]
    intro t e
    exact beq_iff_eq.mpr ((rec.prototype t e).2.symm.trans ans.2.symm)

theorem normal_ok (rec : Records s c.base) (ans : Answer h h' o c m x) :
    s.normalOK m x = true := by
  cases m <;> try rfl
  case setProto t =>
    cases x
    · rfl
    simp only [History.normalOK,Bool.not_true,Bool.false_or,Option.all_eq_true]
    intro u e
    obtain ⟨closed,p⟩ := rec.prototype u e
    exact beq_iff_eq.mpr (p.symm.trans (ans closed rfl))
  case extensible =>
    cases e : s.closed
    · simp [History.normalOK,e]
    simp [History.normalOK,e,ans.2,rec.closed e]
  case own j =>
    cases e : s.excluded j
    · simp [History.normalOK,e]
    simp [History.normalOK,e,ans.2,(rec.missing _ e).2]
  case defineOwn j d =>
    simp only [Answer] at ans
    cases e : s.excluded j
    · simp [History.normalOK,e]
    obtain ⟨closed,miss⟩ := rec.missing _ e
    simp only [History.normalOK,ans,no_define closed miss d]
    simp
  case ownKeys =>
    simp only [History.normalOK,ans.2,ordinaryKeysUnique,decide_true,Bool.true_and,
      Bool.not_eq_true',List.any_eq_false]
    intro j mem
    cases e : s.excluded j
    · simp
    have p := (ordinaryKeysDomain _ _).mp mem
    rw [(rec.missing _ e).2] at p
    contradiction

variable {δ : Dispatch} {seen : Ledger}

theorem classified (rec : Records s c.base) (ess : essential m = true)
    (ans : Answer h h' o c m x) : s.accepts m (.ok x) = true := by
  simp only [History.accepts,ess,normal_ok rec ans,Bool.true_and,List.all_eq_true]
  rintro ⟨k,p⟩ old
  exact property rec old ans

theorem normal_result (plain : Region P h) (mem : P o) (live : h.objects o = some c)
    (ans : Answer h h' o c m x) : normalResult h' m x := by
  cases m <;> try trivial
  case own k =>
    cases x with
    | none => trivial
    | some p =>
      exact clean_populated _ ((plain _ _ live mem).2.1 _ _ ans.2.symm)

theorem closed_result (dispatch : Implements δ) (plain : Region P h) (mem : P o)
    (live : h.objects o = some c) (closed : c.base.extensible = false)
    (ans : Answer h h' o c m x) : closedResult δ h h' o m x := by
  cases m <;> try trivial
  case setProto t =>
    cases x with
    | false => trivial
    | true =>
      intro actual yes
      have got := (report (m := .getProto) (x := c.base.prototype) dispatch plain mem live rfl _).mp yes
      exact got.symm.trans (ans closed rfl)
  case defineOwn k d =>
    cases x with
    | false => trivial
    | true =>
      intro miss
      have no := no_define closed ((absent_iff dispatch plain mem live _).mp miss) d
      exact Bool.noConfusion (ans.trans no)
  case ownKeys =>
    obtain ⟨rfl,rfl⟩ := ans
    intro j
    exact (ordinaryKeysDomain c.base j).trans (observable dispatch plain mem live j).symm

theorem at_boundary (dispatch : Implements δ) (plain : Region P h) (mem : P o)
    (ledger : Tracked P seen h) (live : h.objects o = some c) (has : hasMethod c m = true)
    (ans : Answer h h' o c m x) :
    boundary δ seen ⟨h,h',normal o m x⟩ := by
  refine ⟨⟨_,live,has,?_⟩,normal_result plain mem live ans,?_⟩
  · simp [(plain _ _ live mem).1.noConstruct]
  exact fun closed => closed_result dispatch plain mem live ((ledger.live live).closed closed) ans

theorem missing {t : ObjectId} {u : Cell} (live : h.objects o = some c) (closed : c.base.extensible = false)
    (miss : c.base.own k = none) (found : h.objects t = some u)
    (ans : Answer h h' t u m x) : missingOK o k (normal t m x) := by
  by_cases eq : t = o
  · subst t
    rw [live] at found
    cases found
    cases m <;> try trivial
    case own j =>
      rintro _ rfl
      exact ans.2.trans miss
    case defineOwn j d =>
      cases x
      · trivial
      rintro _ rfl
      exact Bool.noConfusion (ans.trans (no_define closed miss d))
    case ownKeys =>
      intro _ mem
      rw [ans.2] at mem
      have some := (ordinaryKeysDomain _ _).mp mem
      rw [miss] at some
      contradiction
  cases m <;> try trivial
  case own => exact fun e => False.elim (eq e)
  case ownKeys => exact fun e => False.elim (eq e)
  case defineOwn => cases x <;> first | trivial | exact fun e => False.elim (eq e)

end Ecma262.Runtime.InvariantAudit
