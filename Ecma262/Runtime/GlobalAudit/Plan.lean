module

public import Ecma262.Runtime.Script

@[expose] public section

namespace Ecma262.Runtime.GlobalAudit

/-- Keep the actual instantiator at each declaration site. Two
functions of the same name can allocate very different objects. -/
structure Site where
  name : JSString
  create : EnvId → Option PrivateEnv → Program ObjectId
  index : Nat

abbrev Row := VarScoped × Nat
def Site.row (f : Site) : Row := (.function f.name f.create, f.index)

def names (fs : List Site) := fs.map Site.name
def indices (fs : List Site) := fs.map Site.index

def insert (row : Row) (fs : List Site) : List Site :=
  match row with
  | (.binding _,_) => fs
  | (.function n make,i) => if n ∈ names fs then fs else ⟨n,make,i⟩ :: fs

def select (rows : List Row) := rows.foldr insert []

def Has (n : JSString) (xs : List Row) := ∃ make i, (VarScoped.function n make,i) ∈ xs

def Last (f : Site) (xs : List Row) :=
  ∃ before after, xs = before ++ f.row :: after ∧ ¬Has f.name after

variable {n : JSString} {xs : List Row} {f : Site}

theorem has_cons (x : Row) :
    Has n (x :: xs) ↔ (∃ make i, x = (VarScoped.function n make,i)) ∨ Has n xs := by
  simp only [Has,List.mem_cons,eq_comm,exists_or]

theorem selected_names : n ∈ names (select xs) ↔ Has n xs := by
  induction xs generalizing n with
  | nil => simp [names,select,Has]
  | cons x xs ih =>
    rw [has_cons]
    change n ∈ names (insert x (select xs)) ↔ _
    rcases x with ⟨(_|⟨⟩),i⟩
    · simp [insert,ih]
    · simp only [insert]
      split
      next mem =>
        simp only [Prod.mk.injEq,VarScoped.function.injEq,exists_and_left,exists_eq',and_true]
        rw [ih]
        exact ⟨Or.inr,fun h => h.elim (fun eq => eq ▸ ih.mp mem) id⟩
      next =>
        simp only [names,List.map_cons,List.mem_cons]
        simp [eq_comm,← ih,names]


theorem distinct (xs : List Row) : (names (select xs)).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    change (names (insert x (select xs))).Nodup
    rcases x with ⟨(_|⟨⟩),i⟩
    · exact ih
    · simp only [insert]
      split
      · exact ih
      · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem source_order (xs : List Row) : ((select xs).map Site.row).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    change ((insert x (select xs)).map Site.row).Sublist _
    rcases x with ⟨(_|⟨⟩),i⟩
    · exact .cons _ ih
    · simp only [insert]
      split
      · exact .cons _ ih
      · exact .cons_cons _ ih


theorem last_cons (x : Row) : Last f (x :: xs) ↔
    x = f.row ∧ ¬Has f.name xs ∨ Last f xs := by
  constructor
  · rintro ⟨(_|⟨y,ys⟩),zs,eq,unique⟩
    · cases eq
      exact .inl ⟨rfl,unique⟩
    · obtain ⟨_,right⟩ := List.cons.inj eq
      exact .inr ⟨ys,zs,right,unique⟩
  · rintro (⟨rfl,unique⟩|⟨ys,zs,rfl,unique⟩)
    · exact ⟨[],_,rfl,unique⟩
    · exact ⟨x::ys,zs,rfl,unique⟩

theorem selected_iff : f ∈ select xs ↔ Last f xs := by
  induction xs with
  | nil => simp [Last,select]
  | cons x xs ih =>
    rw [last_cons,← ih]
    change f ∈ insert x (select xs) ↔ _
    rcases x with ⟨(_|⟨n,make⟩),i⟩
    · simp [insert,Site.row]
    · simp only [insert,selected_names]
      split
      next has =>
        exact ⟨Or.inr,fun h => h.elim (fun ⟨eq,away⟩ =>
          False.elim (away ((VarScoped.function.inj (Prod.mk.inj eq).1).1 ▸ selected_names.mp has))) id⟩
      next absent =>
        rcases f with ⟨a,b,c⟩
        rw [List.mem_cons]
        apply or_congr _ Iff.rfl
        constructor
        · intro eq
          cases eq
          exact ⟨rfl,mt selected_names.mpr absent⟩
        · rintro ⟨eq,_⟩
          cases eq
          rfl

def winners (ds : List VarScoped) := select ds.zipIdx

theorem lookup {ds : List VarScoped} (chosen : f ∈ winners ds) :
    ds[f.index]? = some (VarScoped.function f.name f.create) :=
  List.mem_zipIdx_iff_getElem?.mp ((source_order ds.zipIdx).subset
    (List.mem_map_of_mem (f := Site.row) chosen))

end Ecma262.Runtime.GlobalAudit
