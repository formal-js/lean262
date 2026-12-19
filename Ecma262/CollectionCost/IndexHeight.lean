module

public import Ecma262.CollectionCost.IndexKeys
public import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Index
open Collections Std Std.DTreeMap.Internal

variable {α : Type}

local instance : Ord Value := ⟨cmp⟩

abbrev Tree (α : Type) := Impl Value (fun _ => Bucket α)

/-- One comparison for each occupied node on the actual search path.
Returning an entire bucket only returns a reference to its existing tail. -/
def visit (q : Value) : Tree α → Nat × Option (Bucket α)
  | .leaf => (0,none)
  | .inner _ k v l r =>
    match cmp q k with
    | .lt => let p := visit q l; (p.1+1,p.2)
    | .gt => let p := visit q r; (p.1+1,p.2)
    | .eq => (1,some v)

theorem visit_value (q : Value) (t : Tree α) :
    (visit q t).2 = @Impl.Const.get? Value (Bucket α) ⟨cmp⟩ t q := by
  induction t with
  | leaf => rfl
  | inner _ k v l r ihl ihr =>
    rw [visit,Impl.Const.get?]
    change _ = match cmp q k with
      | .lt => @Impl.Const.get? Value (Bucket α) ⟨cmp⟩ l q
      | .gt => @Impl.Const.get? Value (Bucket α) ⟨cmp⟩ r q
      | .eq => some v
    cases cmp q k <;> first | rfl | exact ihl | exact ihr

/-- Access returns the draft slot and payload, and a cost in key comparisons. -/
def access (t : Index α) (q : Value) : Nat × Option (Nat × α) :=
  let p := visit (canon q) t.table.inner.inner
  (p.1,p.2.map Prod.fst)

theorem access_value (t : Index α) (q : Value) :
    (t.access q).2 = (unpack t.table[canon q]?).head? := by
  change ((visit (canon q) t.table.inner.inner).2.map Prod.fst) = _
  rw [visit_value]
  change (t.table[canon q]?).map Prod.fst = _
  cases t.table[canon q]? <;> rfl

theorem slots_value (xs : Entries α) (q : Value) (i : Nat) :
    (slots (canon q) i xs).head?.map Prod.snd = lookup q xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rcases a with _|⟨k,v⟩
    · exact ih (i+1)
    simp only [slots,lookup]
    split <;> first | rfl | exact ih (i+1)

theorem slots_position (xs : SetData) (q : Value) (i : Nat) :
    (slots (canon q) i xs).head?.map Prod.fst = (setIndex xs q).map (i+·) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    have step : (slots (canon q) (i+1) xs).head?.map Prod.fst =
        ((setIndex xs q).map (·+1)).map (i+·) := by
      rw [ih,Option.map_map]
      congr 1
      funext j
      simp only [Function.comp_apply]
      omega
    rcases a with _|⟨k,v⟩
    · simp only [slots,setIndex,List.findIdx?_cons]; exact step
    by_cases h : k = canon q
    · simp [slots,h,setIndex,List.findIdx?_cons]
    · simpa only [slots,ite_eq_right h,setIndex,List.findIdx?_cons,Option.any,decide_eq_true_eq]
        using step

theorem Agrees.value {t : Index α} {xs : Entries α} (ok : t.Agrees xs) (q : Value) :
    (t.access q).2.map Prod.snd = lookup q xs := by
  rw [access_value,ok.stored,slots_value]

theorem Agrees.position {t : Index Unit} {xs : SetData} (ok : t.Agrees xs) (q : Value) :
    (t.access q).2.map Prod.fst = setIndex xs q := by
  rw [access_value,ok.stored,slots_position]
  simp

theorem Agrees.has {t : Index α} {xs : Entries α} (ok : t.Agrees xs) (q : Value) :
    (t.access q).2.isSome = Collections.has xs q := by
  rw [Collections.has,← ok.value]; simp

theorem Agrees.setHas {t : Index Unit} {xs : SetData} (ok : t.Agrees xs) (q : Value) :
    (t.access q).2.isSome = Collections.setHas xs q := by
  rw [Collections.setHas,← ok.position]; simp

theorem Agrees.mapGet {t : Index Value} {xs : MapData} (ok : t.Agrees xs) (q : Value) :
    ((t.access q).2.map Prod.snd).getD .undefined = Collections.mapGet xs q := by
  rw [Collections.mapGet,ok.value]

private theorem descend {n child parent : Nat}
    (bound : 4^n ≤ 3^n * (child+1)) (shrink : 4*(child+1) ≤ 3*(parent+1)) :
    4^(n+1) ≤ 3^(n+1) * (parent+1) := by
  rw [Nat.pow_succ,Nat.pow_succ]
  calc
    _ ≤ 3^n * (child+1) * 4 := Nat.mul_le_mul_right 4 bound
    _ = 3^n * (4 * (child+1)) := by ac_rfl
    _ ≤ 3^n * (3 * (parent+1)) := Nat.mul_le_mul_left _ shrink
    _ = _ := by rw [Nat.mul_assoc]

/-- At each edge the subtree size plus one drops by a factor of at
least 4/3. This includes the exceptional small cases of BalancedAtRoot. -/
theorem geometric {t : Tree α} (bal : t.Balanced) (q : Value) (n : Nat)
    (seen : n ≤ (visit q t).1) : 4^n ≤ 3^n * (t.size+1) := by
  induction bal generalizing n with
  | leaf =>
    change n ≤ 0 at seen
    rw [Nat.eq_zero_of_le_zero seen]
    exact Nat.le_refl 1
  | @inner sz k v l r _ _ root eq ihl ihr =>
    change _ ≤ 3^n * (sz+1)
    unfold Impl.BalancedAtRoot delta at root
    cases n with
    | zero => simp
    | succ n =>
      rw [visit] at seen
      cases e : cmp q k <;> simp only [e] at seen
      · exact descend (ihl n (by omega)) (by omega)
      · have zero : n = 0 := by omega
        subst n; simp only [Nat.zero_add,Nat.pow_one]; omega
      · exact descend (ihr n (by omega)) (by omega)

def ceiling (n : Nat) := 3*(n+1).log2+2

theorem Agrees.bound {t : Index α} {xs : Entries α} (ok : t.Agrees xs) (q : Value) :
    (t.access q).1 ≤ ceiling (size xs) := by
  let j := (t.access q).1 / 3
  have depth : 3*j ≤ (visit (canon q) t.table.inner.inner).1 :=
    Nat.mul_div_le _ _
  have path : 4^(3*j) ≤ 3^(3*j) * (t.table.size+1) :=
    geometric t.table.inner.wf.balanced _ _ depth
  have split : 3^(3*j) * 2^j ≤ 4^(3*j) := by
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have lo : 2^j ≤ t.table.size+1 :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans split path) (Nat.pow_pos (by decide))
  have hi : j ≤ (size xs+1).log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans lo (Nat.add_le_add_right ok.size_le 1))
  unfold ceiling
  omega

private theorem square (m : Nat) (large : 4 ≤ m) : m*m ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 3
    · subst m; decide
    have large : 4 ≤ m := by omega
    have ih := ih large
    have h := Nat.mul_le_mul_right m large
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

theorem ceiling_small : Small ceiling := by
  intro k hk
  refine ⟨2^(4*k+5),fun n hn => ?_⟩
  let m := (n+1).log2
  have big : 4*k+5 ≤ m := (Nat.le_log2 (by omega)).mpr (by omega)
  have sq := square m (by omega)
  have exp : 2^m ≤ n+1 := Nat.log2_self_le (by omega)
  have gap := Nat.mul_le_mul_left m big
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm m 4] at gap
  change (3*m+2)*k < n
  rw [Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_assoc] at gap
  omega

end Ecma262.CollectionCost.Index
