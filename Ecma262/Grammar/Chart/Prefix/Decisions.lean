module

public import Ecma262.Grammar.Chart.Prefix.Offsets
public import Ecma262.Grammar.Chart.Prefix.Relation
public import Ecma262.Grammar.Chart.Body

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix
open ASI

variable {c : Config} {ε : Type} {t : Token} {rest : Stream} {test : Filter}

def terminal (c : Config) (t : Token) (test : Filter) : Point → Prop
  | ⟨_,parent,.word w :: _,[],want⟩ =>
      t.text.map Fin.val = w ∧ test parent none = true ∧ permitsGap want false = true
  | ⟨ρ,parent,.token nt args :: _,[],want⟩ =>
      Derives c ρ [.call nt args] (input t.text) [] ∧ test parent (some nt) = true ∧
        permitsGap want false = true
  | _ => False

theorem terminal_iff {x : Point} : terminal c t test x ↔ Hit c t test x := by
  constructor
  · intro h
    unfold terminal at h
    split at h
    · exact .word h.1 h.2.1 h.2.2
    · exact .token h.1 h.2.1 h.2.2
    · contradiction
  · intro h
    cases h with
    | word a b g | token a b g => exact ⟨a,b,g⟩

def now (find : Lookup c ε) (t : Token) (test : Filter) :
    (x : Point) → Except ε (Decidable (Hit c t test x)) := fun x => do
  let d : Decidable (terminal c t test x) ← by
    unfold terminal
    split
    · exact pure inferInstance
    · rename_i ρ parent nt args body want
      exact do
        let d ← derive find ρ [.call nt args] (input t.text) []
        letI := d
        return inferInstance
    · exact pure inferInstance
  return decidable_of_iff _ terminal_iff

def Past (c : Config) (t : Token) (rest : Stream) : Point → Point → Prop
  | ⟨ρ,parent,a::body,before,want⟩, y =>
    ∃ part suffix, before = part ++ suffix ∧
      Derives c ρ [a] (part ++ (suffix ++ t :: rest)) (suffix ++ t :: rest) ∧
      ⟨ρ,parent,body,suffix,want⟩ = y
  | _, _ => False

def Jump (c : Config) (t : Token) (rest : Stream) : Point → Point → Prop
  | ⟨ρ,parent,.opt a :: _,before,want⟩ => fun y => ⟨ρ,parent,[a],before,want⟩ = y
  | ⟨ρ,parent,.noLT :: a :: _,[],want⟩ => fun y =>
    permitsGap want true = true ∧ ⟨ρ,parent,[a],[],some false⟩ = y
  | ⟨ρ,parent,.call nt args :: _,before,want⟩ => fun y =>
    let env := bindArgs c ρ args
    ∃ r ∈ productions c nt, (∀ p b, (p,b) ∈ r.conditions → env p = b) ∧
      acceptsPrefix c env r before t rest ∧
      ⟨env,childRole parent nt,r.rhs,before,want⟩ = y
  | _ => fun _ => False

theorem edge_iff {x y : Point} : (Past c t rest x y ∨ Jump c t rest x y) ↔ Edge c t rest x y := by
  constructor
  · rintro (past|jump)
    · unfold Past at past
      split at past
      · obtain ⟨_,_,rfl,h,rfl⟩ := past
        exact .prior h
      · contradiction
    · unfold Jump at jump
      split at jump
      · subst y; exact .take
      · obtain ⟨g,rfl⟩ := jump; exact .restricted g
      · obtain ⟨_,member,active,ok,rfl⟩ := jump; exact .call member active ok
      · contradiction
  · intro e
    cases e with
    | prior h => exact .inl ⟨_,_,rfl,h,rfl⟩
    | take => exact .inr rfl
    | restricted g => exact .inr ⟨g,rfl⟩
    | call mem active ok => exact .inr ⟨_,mem,active,ok,rfl⟩

abbrev Choices (P : Point → Prop) := {ys : List Point // ∀ y, y ∈ ys ↔ P y}

/-- Every reply is a suffix of one fixed stream. Once scoped to that
query, the suffix's length identifies it including all token trivia. -/
private theorem by_length {env : Env} {body : List Atom} {start ts : Stream}
    (ends : Body.Ends c env body (start ++ ts)) :
    ts.length ∈ ends.val.map List.length ↔ ts ∈ ends.val := by
  constructor
  · intro eq
    obtain ⟨ys,mem,len⟩ := List.mem_map.mp eq
    obtain ⟨pre,split⟩ := Body.suffix ends mem
    have same := congrArg List.length split
    simp only [List.length_append,len,Nat.add_right_cancel_iff] at same
    have right := congrArg (List.drop start.length) split
    rw [List.drop_left,same,List.drop_left] at right
    subst ys; exact mem
  · exact fun mem => List.mem_map_of_mem mem

private def offsets (before rest : Stream) (ends : List Stream) : List Nat :=
  let lengths := ends.map List.length
  let n := before.length + rest.length
  (List.range (before.length+1)).filter fun i => lengths.contains (n-i)

private def sparseOffsets (before rest : Stream) : List Stream → List Nat
  | [] => []
  | ends => Offsets.sparse before.length rest.length (ends.map List.length)

@[csimp] theorem sparseOffsets_eq : offsets = sparseOffsets := by
  funext before rest ends
  cases ends with
  | nil => simp [offsets,sparseOffsets]
  | cons => exact Offsets.exact_order _ _ _

private theorem offsets_eq {env : Env} {body : List Atom} {before rest : Stream}
    (ends : Body.Ends c env body (before ++ rest)) :
    offsets before rest ends.val = (List.range (before.length+1)).filter
      (fun i => decide (before.drop i ++ rest ∈ ends.val)) := by
  unfold offsets
  apply List.filter_congr
  intro i mem
  have bound := List.mem_range.mp mem
  have ee : (before.take i ++ (before.drop i ++ rest)) = before ++ rest := by
    rw [← List.append_assoc,List.take_append_drop]
  have hit : ((before.drop i ++ rest).length ∈ ends.val.map List.length) ↔
      (before.drop i ++ rest ∈ ends.val) := by
    let e : Body.Ends c env body (before.take i ++ (before.drop i ++ rest)) :=
      ⟨ends.val,by rw [ee]; exact ends.property⟩
    exact by_length e
  have len : (before.drop i ++ rest).length = before.length + rest.length - i := by
    simp only [List.length_append, List.length_drop]; omega
  rw [Bool.eq_iff_iff,List.contains_iff_mem,decide_eq_true_eq,← len]
  exact hit

def pastFrom (find : Lookup c ε) (t : Token) (rest : Stream) :
    (x : Point) → (src : Stream) → src = x.before ++ t :: rest →
    Except ε (Choices (Past c t rest x))
  | ⟨_,_,[],_,_⟩, _, _ => .ok ⟨[],by simp [Past]⟩
  | ⟨ρ,parent,a::body,before,want⟩, src, eq => do
    let actual ← deriveAll find ρ [a] src
    let ends : Body.Ends c ρ [a] (before ++ t :: rest) := eq ▸ actual
    let indices := offsets before (t :: rest) ends.val
    return ⟨indices.map (fun i => ⟨ρ,parent,body,before.drop i,want⟩),by
      intro y
      simp only [List.mem_map,indices,offsets_eq ends,List.mem_filter,decide_eq_true_eq,ends.property,Past]
      constructor
      · rintro ⟨i,⟨_,hit⟩,rfl⟩
        refine ⟨before.take i,before.drop i,(List.take_append_drop ..).symm,?_,rfl⟩
        rwa [← List.append_assoc,List.take_append_drop]
      · rintro ⟨part,suffix,rfl,h,rfl⟩
        exact ⟨part.length,⟨List.mem_range.mpr (by simp; omega),by
          rw [List.drop_left,List.append_assoc]; exact h⟩,by rw [List.drop_left]⟩⟩

def past (find : Lookup c ε) (t : Token) (rest : Stream) (x : Point) :
    Except ε (Choices (Past c t rest x)) := pastFrom find t rest x _ rfl

def accepts (find : Lookup c ε) (env : Env) (r : Rule) (before : Stream) (t : Token)
    (rest : Stream) : Except ε (Decidable (acceptsPrefix c env r before t rest)) := by
  unfold acceptsPrefix
  split
  · exact pure inferInstance
  · exact do
      let d ← derive find env r.rhs (before ++ t :: rest) rest
      letI := d
      return inferInstance

def enabled (env : Env) (r : Rule) :
    Decidable (∀ p b, (p,b) ∈ r.conditions → env p = b) :=
  decidable_of_iff (∀ pair ∈ r.conditions, env pair.1 = pair.2) (by
    constructor
    · exact fun h p b m => h (p,b) m
    · rintro h ⟨p,b⟩ m; exact h p b m)

def choose {α : Type} (P : α → Prop) (check : (x : α) → Except ε (Decidable (P x)))
    (mk : α → Point) : (xs : List α) →
    Except ε (Choices fun y => ∃ x ∈ xs, P x ∧ mk x = y)
  | [] => .ok ⟨[],by simp⟩
  | x::xs => do
    let more ← choose P check mk xs
    match ← check x with
    | .isTrue yes => return ⟨mk x :: more.val,by
        intro y
        simp [List.mem_cons,more.property,or_and_right,exists_or,yes,eq_comm]⟩
    | .isFalse no => return ⟨more.val,by
        intro y
        simp [List.mem_cons,more.property,or_and_right,exists_or,no]⟩

def jump (find : Lookup c ε) (t : Token) (rest : Stream) (x : Point) :
    Except ε (Choices (Jump c t rest x)) := by
  unfold Jump
  split
  · rename_i ρ parent a _ before want
    exact .ok ⟨[⟨ρ,parent,[a],before,want⟩],by intro y; rw [List.mem_singleton,eq_comm]⟩
  · rename_i ρ parent a body want
    by_cases h : permitsGap want true = true
    · exact .ok ⟨[⟨ρ,parent,[a],[],some false⟩],by simp [h,eq_comm]⟩
    · exact .ok ⟨[],by simp [h]⟩
  · rename_i ρ parent nt args body before want
    let env := bindArgs c ρ args
    let P := fun r : Rule =>
      (∀ p b, (p,b) ∈ r.conditions → env p = b) ∧ acceptsPrefix c env r before t rest
    let check : (r : Rule) → Except ε (Decidable (P r)) := fun r => do
      match enabled env r with
      | .isFalse no => return .isFalse (fun h => no h.1)
      | .isTrue yes =>
        match ← accepts find env r before t rest with
        | .isFalse no => return .isFalse (fun h => no h.2)
        | .isTrue accepted => return .isTrue ⟨yes,accepted⟩
    let make := fun r : Rule => Point.mk (Snapshot.pack env).read (childRole parent nt) r.rhs before want
    exact do
      let rows ← choose P check make (productions c nt)
      return ⟨rows.val,fun y => by rw [rows.property]; simp only [P,make,env,and_assoc,Snapshot.materialize]⟩
  · exact .ok ⟨[],by simp⟩

def expandWith (seen : Token) (find : Lookup c ε) (t : Token) (rest : Stream) (test : Filter) (x : Point) :
    Except ε (Graph.Expansion (Edge c seen rest) (Hit c t test) x) := do
  let direct ← now find t test x
  let p ← past find seen rest x
  let j ← jump find seen rest x
  return ⟨direct,p.val ++ j.val,fun y => by
    rw [List.mem_append,p.property,j.property,edge_iff]⟩

def expand (find : Lookup c ε) (t : Token) (rest : Stream) (test : Filter) (x : Point) :
    Except ε (Graph.Expansion (Edge c t rest) (Hit c t test) x) :=
  expandWith t find t rest test x

def query (find : Lookup c ε) (exhausted : ε) (fuel : Nat) (t : Token) (rest : Stream)
    (test : Filter) (x : Point) : Except ε (Decidable (Reached c t rest test x)) := do
  let path ← Graph.decidePath (expand find t rest test) exhausted x fuel
  return @decidable_of_iff _ _ path_iff path

end Ecma262.Grammar.Chart.Prefix
