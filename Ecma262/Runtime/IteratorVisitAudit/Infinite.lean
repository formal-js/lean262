module

public import Ecma262.Runtime.IteratorVisitAudit.Identity

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit.Identity
open ReferenceRecords
open ArrayFrom.Closing (record)
open IteratorConstructors (Installed)
open IteratorTransformAudit (publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Realm} {h f : Heap} {o id ret : ObjectId} {a b : α} {p : Plan α σ}
  {log : List (Value × Value)} {n : Nat} {out : Outcome Value}

theorem Source.unchanged (s : Source r h o id ret)
    (pre : p.Prefix (ecmaDispatch r) r (record o id true) (.object id) a n h f log b) :
    f = h := by
  generalize eq : h = start at pre
  induction pre with
  | nil => rfl
  | cons first _ ih =>
    obtain ⟨_,take,call,_⟩ := first
    rw [←eq,s.yielded] at take
    obtain ⟨rfl,_⟩ := take
    rw [identity_call s.identity] at call
    exact (ih call.1.symm).trans (call.1.trans eq)

/-- A concrete source returning the same result forever. The installed
identity callback returns undefined, so these plans never select an
early answer. Neither a made-up exhaustion nor an overflow exception
can supply a finite completion. -/
theorem Source.no_walk (s : Source r h o id ret)
    (go : ∀ x, ∃ y, p.decide x .null .undefined = .inl y) :
    ¬p.walk (ecmaDispatch r) r (record o id true) (.object id) a n h f out := by
  rintro ⟨_,_,_,history,last⟩
  rw [s.unchanged history] at last
  cases out with
  | ok v =>
    rcases last with ⟨done,_⟩|⟨_,_,_,_,take,act,eq,_⟩
    · rw [s.yielded] at done; cases done.2
    · rw [s.yielded] at take
      obtain ⟨rfl,eq'⟩ := take
      cases eq'
      rw [identity_call s.identity] at act
      cases act.2
      obtain ⟨_,cont⟩ := go _
      rw [cont] at eq; contradiction
  | error e =>
    rcases last with fail|⟨_,_,take,bad⟩
    · rw [s.yielded] at fail; cases fail.2
    · rw [s.yielded] at take
      obtain ⟨rfl,eq⟩ := take
      cases eq
      rcases bad with ⟨_,_,_,_,_,act,_⟩|⟨_,_,_,act,eq,_⟩
      · rw [identity_call s.identity] at act; cases act.2
      · rw [identity_call s.identity] at act
        cases act.2
        obtain ⟨_,cont⟩ := go _
        rw [cont] at eq; contradiction

def continues : Op → Prop
  | .visit .every => False
  | _ => True

theorem Source.no_algorithm (s : Source r h o id ret) (op : Op) (always : continues op)
    (tail : List Value) :
    ¬algorithm (ecmaDispatch r) r op (.object o) (.object id :: tail) h f out := by
  cases op with
  | visit mode =>
    change ¬visit _ _ _ _ (.object id) _ _ _
    rw [visit,fixed_bind (s.started s.identity)]
    apply s.no_walk
    cases mode <;> first | (cases always; done) | exact fun _ => ⟨(),rfl⟩
  | reduce =>
    change ¬reduce _ _ _ (.object id) tail[0]? _ _ _
    rw [reduce,fixed_bind (s.started s.identity)]
    cases tail with
    | nil =>
      have fixed : seed (ecmaDispatch r) r (record o id true) none h = success (.null,1) h := by
        rw [seed,fixed_bind s.yielded]
      rw [List.getElem?_nil,fixed_bind fixed]
      exact s.no_walk (fun _ => ⟨.undefined,rfl⟩)
    | cons v rest =>
      change ¬followed (success (v,0)) _ h f out
      rw [followed_success]
      exact s.no_walk (fun _ => ⟨.undefined,rfl⟩)

theorem Source.no_completion (s : Source r h o id ret) (live : Installed r h)
    (op : Op) (always : continues op) (tail : List Value) :
    ¬Runs (ecmaDispatch r) h (publicCall r op.member (.object o) (.object id :: tail)) f out := by
  obtain ⟨fn,link⟩ := live.methods _ (listed op r)
  rw [public_iff live link]
  cases out with
  | ok _ =>
    rintro ⟨_,act,_⟩
    exact (s.entered fn).no_algorithm op always tail act
  | error _ =>
    rintro ⟨_,_,_,act,_⟩
    exact (s.entered fn).no_algorithm op always tail act

end Ecma262.Runtime.IteratorVisitAudit.Identity
