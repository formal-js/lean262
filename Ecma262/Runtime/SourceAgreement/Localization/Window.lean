module

public import Ecma262.Runtime.SourceAgreement.Localization.AsyncArrow

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Paths
open Grammar Layouts Nesting Residual Categories

inductive Guard
  | exact (word : List Nat)
  | identifier
  | square
  | finished
  | token (nt : NT)

def values : Guard → List Categories.Kind
  | .exact w => [kind w]
  | .identifier => [.ordinary]
  | .square => [kind [91]]
  | .finished => []
  | .token nt => possibilities nt

def meets : Guard → Guard → Bool
  | .finished,.finished => true
  | .exact x,.exact y => x == y
  | .exact x,.token nt => x != [46,46,46] && (possibilities nt).contains (kind x)
  | .token nt,.exact x => x != [46,46,46] && (possibilities nt).contains (kind x)
  | a,b => (values a).any fun x => (values b).contains x

/-- A computed property name starts with a bracket and ends at its
matching close. Treating that whole span as one guard exposes the next
word, including the distinction between `[e](` and `[e]:`. -/
def group : Guard → Bool
  | .square => true
  | _ => false

def overlaps : List Guard → List Guard → Bool
  | x :: xs,y :: ys => meets x y && (group x != group y || overlaps xs ys)
  | _,_ => true

def window (c : Config) : Nat → Nat → List Atom → List (List Guard)
  | 0,_,_ | _,0,_ => [[]]
  | _,_,[] => [[.finished]]
  | n+1,k+1,.word w :: tail => (window c n k tail).map (.exact w :: ·)
  | n+1,k+1,.token nt _ :: tail => (window c n k tail).map (.token nt :: ·)
  | n+1,k+1,.call nt _ :: tail =>
    if nt == .Identifier then (window c n k tail).map (.identifier :: ·) else
    if nt == .ComputedPropertyName then (window c n k tail).map (.square :: ·) else
    if nt == .AssignmentExpression then [[]] else
    (rows c nt).flatMap fun sub => window c n (k+1) (sub ++ tail)
  | _,_,_ => [[]]

def matchWindow (c : Config) (n k : Nat) (x y : List Atom) :=
  (window c n k x).any fun a => (window c n k y).any (overlaps a)

def clash (c : Config) (n m i j : Nat) : List (List Atom) → Bool
  | [] => false
  | x :: xs => (xs.any fun y => startsEqual c n m x y && matchWindow c i j x y) || clash c n m i j xs


def Accepts (t : Token) : Guard → Prop
  | .exact word => t.text.map Fin.val = word
  | .identifier => kind (t.text.map Fin.val) = .ordinary
  | .token nt => kind (t.text.map Fin.val) ∈ possibilities nt ∧ t.text.map Fin.val ≠ [46,46,46]
  | .square => t.text.map Fin.val = [91]
  | .finished => False

theorem label (h : Accepts t g) : kind (t.text.map Fin.val) ∈ values g := by
  cases g with
  | exact w => exact List.mem_singleton.mpr (congrArg kind h)
  | identifier => exact List.mem_singleton.mpr h
  | square => exact List.mem_singleton.mpr (congrArg kind h)
  | token => exact h.1
  | finished => contradiction

theorem hit (h : Accepts t x) (k : Accepts t y) : meets x y = true := by
  have same := List.any_eq_true.mpr
    ⟨_,label h,List.contains_iff_mem.mpr (label k)⟩
  cases x <;> cases y <;> first | exact same | contradiction | rfl | skip
  · exact beq_iff_eq.mpr (Eq.trans (Eq.symm h) k)
  · unfold Accepts at h k
    subst_vars
    exact Bool.and_eq_true_iff.mpr ⟨by simpa using k.2,List.contains_iff_mem.mpr k.1⟩
  · unfold Accepts at h k
    subst_vars
    exact Bool.and_eq_true_iff.mpr ⟨by simpa using h.2,List.contains_iff_mem.mpr h.1⟩

def Chunk (g : Guard) (t : Token) (tail : Stream) :=
  if group g then Enclosure.Whole (t :: tail) ∧ depth (t :: tail) = 0 else tail = []

theorem aligned (p : Chunk g t first) (q : Chunk h t second) (same : group g = group h)
    (eq : first ++ left = second ++ right) : left = right := by
  unfold Chunk at p q
  rw [same] at p
  split at p <;> rename_i test
  · rw [ite_eq_left test] at q
    have k : (t :: first) ++ left = (t :: second) ++ right := congrArg (t :: ·) eq
    have u := p.1.unique q.1 p.2 q.2 k
    rw [u] at k
    exact List.append_cancel_left k
  · rw [ite_eq_right test] at q
    simp only [p,q,List.nil_append] at eq
    exact eq

inductive Prefix : List Guard → Stream → Prop
  | any : Prefix [] ts
  | done : Prefix [.finished] []
  | cons : Accepts t g → Chunk g t chunk → Prefix gs ts →
      Prefix (g :: gs) (t :: (chunk ++ ts))

theorem Prefix.one (a : Accepts t g) (single : group g = false) (p : Prefix gs ts) :
    Prefix (g :: gs) (t :: ts) :=
  .cons (chunk := []) a (by simp [Chunk,single]) p

private theorem comparePrefix (p : Prefix a ts) (q : Prefix b us) (eq : ts = us) :
    overlaps a b = true := by
  induction p generalizing b us with
  | any => cases b <;> rfl
  | done => cases eq; cases q <;> rfl
  | cons h c _ ih =>
    cases q with
    | any => rfl
    | done => contradiction
    | cons k d more =>
      obtain ⟨rfl,rest⟩ := List.cons.inj eq
      refine Bool.and_eq_true_iff.mpr ⟨hit h k,Bool.or_eq_true_iff.mpr ?_⟩
      apply Decidable.or_iff_not_imp_left.mpr
      intro yes
      exact ih more (aligned c d (by simpa using yes) rest)

theorem Prefix.overlap (p : Prefix a ts) (q : Prefix b ts) : overlaps a b = true :=
  comparePrefix p q rfl

private theorem computed (p : Licensed c .ComputedPropertyName env ts rest xs) :
    ∃ t tail, ts = t :: tail ∧ Accepts t .square ∧ Chunk .square t tail := by
  have whole := Enclosure.intact p rfl (n := 0) rfl
  have balanced : depth ts = 0 := (summary p rfl).balance
  obtain ⟨_,m,a⟩ := layout rfl p
  change _ ∈ [[Atom.word [91], .call .AssignmentExpression [.on .In,.pass .Yield,.pass .Await],
    .word [93]]] at m
  cases List.mem_singleton.mp m
  obtain ⟨t,_,rfl,h,_⟩ := Holes.stripWord a
  have eq := p.span.symm
  simp only [List.flatMap_cons,Node.span,List.cons_append,List.nil_append] at eq
  subst ts
  exact ⟨_,_,rfl,h,whole,balanced⟩

inductive Input (c : Config) : List Atom → Stream → Prop
  | nil : Input c [] []
  | word (t : Token) (rest : Input c slots xs) :
      Input c (.word (t.text.map Fin.val) :: slots) (t :: xs)
  | token (ok : Accepts t (.token nt)) (rest : Input c slots xs) :
      Input c (.token nt args :: slots) (t :: xs)
  | call (syn : LexicalAudit.syntactic nt) (lic : Licensed c nt env ts suffix children)
      (rest : Input c slots xs) : Input c (.call nt args :: slots) (ts ++ xs)

theorem Input.append (a : Input c x xs) (b : Input c y ys) :
    Input c (x ++ y) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | word _ _ ih => exact .word _ ih
  | token k _ ih => exact .token k ih
  | call s p _ ih =>
    rw [List.append_assoc]
    exact .call s p ih

theorem input (p : Fits c env slots xs) (s : Supplied c xs rest) :
    Input c slots (xs.flatMap Node.span) := by
  induction p with
  | done => exact .nil
  | word t _ ih => exact .word t (ih s.tail)
  | token _ ih =>
    cases s.head with
    | token cat d => exact .token ⟨Categories.member cat d,fun h => Spread.notSpecial cat d (.inl h)⟩ (ih s.tail)
  | call syn p _ ih => exact .call syn p (ih s.tail)

theorem Input.scan (p : Input c slots ts) (n k : Nat) :
    ∃ gs ∈ window c n k slots, Prefix gs ts := by
  induction n generalizing k slots ts with
  | zero => exact ⟨[],by rw [window];simp,.any⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨[],by simp [window],.any⟩
    | succ k =>
      cases p with
      | nil => exact ⟨[.finished],.head _,.done⟩
      | word t more =>
        obtain ⟨_,m,p⟩ := ih more k
        exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,.one rfl rfl p⟩
      | token ok more =>
        obtain ⟨_,m,p⟩ := ih more k
        exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,.one ok rfl p⟩
      | call syn lic more =>
        rw [window]
        split
        · rename_i eq
          cases beq_iff_eq.mp eq
          obtain ⟨t,rfl,name⟩ := Categories.identifier lic
          obtain ⟨_,m,p⟩ := ih more k
          exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,.one name rfl p⟩
        split
        · rename_i eq
          cases beq_iff_eq.mp eq
          obtain ⟨t,tail,rfl,name,chunk⟩ := computed lic
          obtain ⟨_,m,p⟩ := ih more k
          exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,.cons name chunk p⟩
        split
        · exact ⟨[],.head _,.any⟩
        · obtain ⟨_,m,h⟩ := layout syn lic
          have inner := input h (lic.children syn)
          rw [lic.span] at inner
          obtain ⟨_,l,p⟩ := ih (inner.append more) (k+1)
          exact ⟨_,List.mem_flatMap.mpr ⟨_,m,l⟩,p⟩

theorem crossing (p : Fits c env x xs) (u : Supplied c xs rest)
    (q : Fits c env y ys) (v : Supplied c ys rest)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) (i j : Nat) :
    matchWindow c i j x y = true := by
  obtain ⟨_,a,h⟩ := (input p u).scan i j
  obtain ⟨_,b,k⟩ := (input q v).scan i j
  rw [eq] at h
  exact List.any_eq_true.mpr ⟨_,a,List.any_eq_true.mpr ⟨_,b,h.overlap k⟩⟩

end Ecma262.Runtime.SourceAgreement.Localization.Paths
