module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Payload

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar

inductive Head
  | primary | super | importCall | target
  deriving DecidableEq

def subject : Stream → Head
  | [] => .target
  | t :: _ => if spellingOf t = superWord then .super
    else if spellingOf t = importWord then .importCall else .primary

def NonNew (ts : Stream) := ∀ t tail, ts = t :: tail → spellingOf t ≠ newWord

/-- A primary or the initial keyword of a call or property. The
initial `new` of `new.target` joins the preceding `new` tokens.
Its first trailer therefore has a mandatory dot and no subject. -/
structure Seed (ts : Stream) (h : Head) : Prop where
  origin : subject ts = h
  ends : NotOptional ts
  starts : NonNew ts
  alone : ∀ {tail form start}, ts = start ++ tail → Payload tail form → start = []

inductive Spine : Stream → Head → List Step → Prop
  | base : Seed ts h → Spine ts h []
  | step : Spine pre h steps → Trailer ts s →
      (pre = [] → s.form.property = true) → Spine (pre ++ ts) h (s :: steps)

theorem Spine.ends (p : Spine xs h steps) : NotOptional xs := by
  cases p with
  | base init => exact init.ends
  | step _ next _ => exact next.noEnd _

theorem Spine.starts (p : Spine xs h steps) : NonNew xs := by
  induction p with
  | base init => exact init.starts
  | @step pre _ _ ts s _ next first ih =>
    intro t tail eq
    cases pre with
    | cons =>
      cases eq
      exact ih _ _ rfl
    | nil =>
      obtain ⟨a,b,rfl,m,_⟩ := next.parts
      unfold Mark at m
      rw [first rfl] at m
      simp only [ite_true] at m
      split at m <;>
        obtain ⟨_,rfl,k⟩ := m <;> cases eq <;> rw [k] <;> decide

private theorem disjoint (base : Seed xs h) (next : Trailer ys s)
    (first : pre = [] → s.form.property = true) (eq : xs = pre ++ ys) : False := by
  obtain ⟨a,b,rfl,m,body⟩ := next.parts
  rw [←List.append_assoc] at eq
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp (base.alone eq body)
  unfold Mark at m
  rw [first rfl] at m
  split at m <;> simp at m

theorem Spine.equal (p : Spine xs h steps) (q : Spine ys k trail) (eq : xs = ys) :
    h = k ∧ steps = trail := by
  induction p generalizing ys k trail with
  | base init =>
    cases q with
    | base other =>
      cases eq
      exact ⟨init.origin.symm.trans other.origin,rfl⟩
    | step _ next first => exact (disjoint init next first eq).elim
  | step p next first ih =>
    cases q with
    | base init => exact (disjoint init next first eq.symm).elim
    | step q last _ =>
      obtain ⟨same,rfl⟩ := next.unique last p.ends q.ends eq
      obtain ⟨rfl,rfl⟩ := ih q same
      exact ⟨rfl,rfl⟩

structure Frame where
  constructors : Nat
  subject : Head
  steps : List Step

def Trace (ts : Stream) (f : Frame) :=
  ∃ pre body, ts = pre ++ body ∧ pre.length = f.constructors ∧
    (∀ t ∈ pre, spellingOf t = newWord) ∧ Spine body f.subject f.steps

private theorem separate (p : NonNew xs)
    (f : ∀ t ∈ b, spellingOf t = newWord) (eq : b = a ++ extra) (e : xs = extra ++ ys) :
    extra = [] := by
  cases extra with
  | nil => rfl
  | cons t more =>
    rw [eq] at f
    exact (p t _ e (f t (List.mem_append_right _ (.head _)))).elim

theorem Trace.unique (p : Trace ts x) (q : Trace ts y) : x = y := by
  obtain ⟨a,b,l,i,h,u⟩ := p
  obtain ⟨d,e,r,j,k,v⟩ := q
  have eq := l.symm.trans r
  have same : a = d := by
    rcases List.append_eq_append_iff.mp eq with ⟨extra,t,w⟩|⟨extra,t,w⟩
    · obtain rfl := separate u.starts k t w
      simpa using t.symm
    · obtain rfl := separate v.starts h t w
      simpa using t
  cases same
  obtain ⟨head,steps⟩ := u.equal v (List.append_cancel_left eq)
  have count := i.symm.trans j
  cases x;cases y
  cases head;cases steps;cases count;rfl

def Frame.bump (f : Frame) : Frame := {f with constructors := f.constructors + 1}

def Frame.add (f : Frame) (s : Step) : Frame := {f with steps := s :: f.steps}

def Frame.start (h : Head) : Frame := ⟨0,h,[]⟩

/-- The body after leading `new` tokens is nonempty once the first
trailer of `new.target` has been supplied. -/
def Frame.ready (f : Frame) : Prop := f.subject ≠ .target ∨ f.steps ≠ []

theorem Seed.trace (s : Seed ts h) : Trace ts (Frame.start h) :=
  ⟨[],ts,rfl,rfl,by simp,.base s⟩

theorem Trace.bump (p : Trace xs f) (h : spellingOf t = newWord) : Trace (t :: xs) f.bump := by
  obtain ⟨a,b,rfl,i,k,v⟩ := p
  refine ⟨t :: a,b,rfl,congrArg (· + 1) i,?_,v⟩
  intro u m
  exact (List.mem_cons.mp m).elim (fun e => e.symm ▸ h) (k u)

theorem Trace.add (p : Trace xs f) (q : Trailer ys s)
    (k : f.ready ∨ s.form.property = true) : Trace (xs ++ ys) (f.add s) := by
  obtain ⟨a,b,rfl,i,h,v⟩ := p
  refine ⟨a,b ++ ys,List.append_assoc _ _ _,i,h,.step v q ?_⟩
  rintro rfl
  apply k.resolve_left
  intro ready
  generalize eh : f.subject = origin at v
  generalize es : f.steps = trail at v
  cases trail with
  | nil =>
    have start {ts h} (q : Spine ts h []) : subject ts = h := by
      cases q with
      | base seed => exact seed.origin
    exact ready.elim (fun no => no (eh.trans (start v).symm)) (fun no => no es)
  | cons =>
    have impossible {ts h x xs} (q : Spine ts h (x :: xs)) : ts ≠ [] := by
      cases q with
      | step _ trailer _ => exact fun e => trailer.nonempty (List.append_eq_nil_iff.mp e).2
    exact impossible v rfl

end Ecma262.Runtime.SourceAgreement.Localization.Chains
