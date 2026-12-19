module

public import Ecma262.Runtime.SourceAgreement.Localization.Residual

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Residual
open Grammar Layouts Nesting

def initial : List Atom → Option Int
  | .word w :: _ => some (physical w).2
  | .call .Initializer _ :: _ => some 2
  | _ => none

def afterFirst : List Atom → Option Int
  | .call child _ :: tail => if delta child == 0 then initial tail else none
  | _ => none

def forced : List Atom → Option Int
  | [.call .CoalesceExpression _] => some 5
  | slots => afterFirst slots

def Present (k : Int) (ts : Stream) :=
  ∃ pre t post, ts = pre ++ t :: post ∧ depth pre = 0 ∧ (stamp t).2 = k

private theorem initializer (p : Licensed c .Initializer env ts rest xs) :
    ∃ t tail, ts = t :: tail ∧ stamp t = (0,2) := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word [61], .call .AssignmentExpression [.pass .In,.pass .Yield,.pass .Await]]] at m
  cases List.mem_singleton.mp m
  rw [←p.span]
  generalize e : [61] = op at h
  cases h with
  | word t _ => exact ⟨_,_,rfl,by rw [stamp,←e];rfl⟩

private theorem begins (h : Fits c env slots xs) (yes : initial slots = some k) :
    ∃ t tail, xs.flatMap Node.span = t :: tail ∧ (stamp t).2 = k := by
  unfold initial at yes
  split at yes
  · cases h with
    | word t _ => exact ⟨_,_,rfl,Option.some.inj yes⟩
  · cases h with
    | call _ p _ =>
      obtain ⟨t,tail,eq,stampEq⟩ := initializer p
      simp only [List.flatMap_cons,Node.span,eq,List.cons_append]
      exact ⟨_,_,rfl,by rw [stampEq];exact Option.some.inj yes⟩
  · contradiction

private theorem after (h : Fits c env slots xs) (yes : afterFirst slots = some k) :
    Present k (xs.flatMap Node.span) := by
  unfold afterFirst at yes
  split at yes
  · split at yes
    · rename_i zero
      cases h with
      | call syn p tail =>
        obtain ⟨t,rest,eq,level⟩ := begins tail yes
        rw [List.flatMap_cons,Node.span,eq]
        exact ⟨_,_,_,rfl,(summary p syn).balance.trans (beq_iff_eq.mp zero),level⟩
    · contradiction
  · contradiction

theorem present (h : Fits c env slots xs) (yes : forced slots = some k) :
    Present k (xs.flatMap Node.span) := by
  unfold forced at yes
  split at yes
  · cases yes
    cases h with
    | call syn p next =>
      cases next
      obtain ⟨row,m,sub⟩ := layout syn p
      have hit : afterFirst row = some 5 := by
        have k : ((rows c .CoalesceExpression).map afterFirst) = [some 5] := rfl
        have mem := List.mem_map_of_mem (f := afterFirst) m
        rw [k] at mem
        exact List.mem_singleton.mp mem
      simpa only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,p.span] using
        after sub hit
  · exact after h yes

def excludes (x y : List Atom) :=
  match x,forced y with
  | [.call nt _],some k => decide (k < threshold nt)
  | _,_ => false

theorem compatible (a : Fits c env x xs) (b : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : excludes x y = false := by
  unfold excludes
  split
  · rename_i nt _ k eqY
    cases a with
    | call syn p more =>
      cases more
      obtain ⟨_,_,_,right,zero,level⟩ := present b eqY
      rw [←eq] at right
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at right
      apply Bool.eq_false_iff.mpr
      intro lt
      exact (summary p syn).hidden (of_decide_eq_true lt) _ _ _ right zero level
  · rfl


def startsEqual (c : Config) (n m : Nat) (x y : List Atom) :=
  Comma.crosses c n m x y && !excludes x y && !excludes y x

def branching (c : Config) (n m : Nat) : List (List Atom) → Bool
  | [] => false
  | x :: xs => xs.any (startsEqual c n m x) || branching c n m xs

theorem overlapping (a : Fits c env x xs) (ax : Supplied c xs rest)
    (b : Fits c env y ys) (by' : Supplied c ys rest)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) (n m : Nat) :
    startsEqual c n m x y = true := by
  have prior : Comma.crosses c n m x y = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨conflict_of n a b eq,Categories.compatible a ax b by' eq m⟩,
      Comma.edge_agree a b eq true⟩,Comma.edge_agree a b eq false⟩
  simp [startsEqual,prior,compatible a b eq,compatible b a eq.symm]

private theorem choose (h : branching c n m all = false) (l : x ∈ all) (r : y ∈ all)
    (a : Fits c env x xs) (ax : Supplied c xs rest)
    (b : Fits c env y ys) (by' : Supplied c ys rest)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : x = y := by
  induction all with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨none,k⟩ := Bool.or_eq_false_iff.mp h
    have bad := List.any_eq_false.mp none
    rcases List.mem_cons.mp l with rfl|u <;> rcases List.mem_cons.mp r with rfl|v
    · rfl
    · exact (bad _ v (overlapping a ax b by' eq n m)).elim
    · exact (bad _ u (overlapping b by' a ax eq.symm n m)).elim
    · exact ih k u v

private theorem pieces (h : Fits c env slots xs) (yes : initial slots = some k)
    (change : ∀ t tail, xs.flatMap Node.span = t :: tail → (stamp t).1 = 0)
    (p : Licensed c nt env' ts rest sub) (syn : LexicalAudit.syntactic nt = true)
    (zero : delta nt = 0) (high : k < threshold nt) :
    ∃ t tail, xs.flatMap Node.span = t :: tail ∧ Marker false k ts t tail := by
  obtain ⟨t,tail,e,level⟩ := begins h yes
  exact ⟨_,_,e,⟨(summary p syn).balance.trans zero,change _ _ e,level,(summary p syn).hidden high⟩⟩

private theorem firstInitializer (h : Fits c env [.call .Initializer args] xs)
    (e : xs.flatMap Node.span = t :: tail) : (stamp t).1 = 0 := by
  cases h with
  | call _ p more =>
    cases more
    obtain ⟨u,_,eq,rank⟩ := initializer p
    simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,eq] at e
    cases e
    rw [rank]

def initCase : List Atom → Bool
  | [.call nt _, .call .Initializer _] => (delta nt == 0) && decide (2 < threshold nt)
  | _ => false

private theorem initWidth (p : Fits c env slots xs) (q : Fits c env slots ys)
    (yes : initCase slots = true)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : xs.map width = ys.map width := by
  unfold initCase at yes
  split at yes
  · cases p with
    | call syn a rest =>
      cases q with
      | call _ b tail =>
        obtain ⟨zero,high⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨t,_,left,l⟩ := pieces rest (k := 2) rfl (fun _ _ => firstInitializer rest)
          a syn (beq_iff_eq.mp zero) (of_decide_eq_true high)
        obtain ⟨u,_,right,r⟩ := pieces tail (k := 2) rfl (fun _ _ => firstInitializer tail)
          b syn (beq_iff_eq.mp zero) (of_decide_eq_true high)
        rw [List.flatMap_cons,List.flatMap_cons,Node.span,Node.span] at eq
        have same := eq
        rw [left,right] at same
        obtain ⟨rfl,_⟩ := l.same r same
        exact congrArg (List.cons _) (equalWidths rest tail rfl (List.append_cancel_left eq))
  · contradiction


def markerResolved (c : Config) (n m d : Nat) (nt : NT) :=
  LexicalAudit.syntactic nt && ((rows c nt).all (fun x => Enclosure.determined c d x || initCase x)) &&
    !branching c n m (rows c nt)

theorem markerSound (yes : markerResolved c n m d nt = true) : Safe c n m d nt := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  simp only [markerResolved,Bool.and_eq_true,Bool.not_eq_true'] at yes
  obtain ⟨⟨syn,widths⟩,no⟩ := yes
  rcases bad with ⟨ne,_⟩|⟨rfl,fail,diff⟩
  · exact ne (choose no l r a (p.children syn) b (q.children syn) (p.span.trans q.span.symm))
  · have yes := Bool.or_eq_true_iff.mp (List.all_eq_true.mp widths _ l)
    exact diff (initWidth a b (yes.resolve_left (by rw [fail];decide)) (p.span.trans q.span.symm))

def sites (c : Config) (n m d : Nat) :=
  (Enclosure.sites c n m d).filter fun nt => !markerResolved c n m d nt




theorem remaining (h : Enclosure.Open c n m d w) : Located c n m d w (sites c n m d) :=
  (located h).refine _ fun _ yes => markerSound yes


end Ecma262.Runtime.SourceAgreement.Localization.Residual
