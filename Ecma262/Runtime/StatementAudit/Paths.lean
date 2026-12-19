module

public import Ecma262.Runtime.StatementAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar

variable {c : Config} {nt : NT} {x : Node} {path : List Nat} {tail : Bool}
    {s : Site} {sites : List Site}

/-- Child indices are stored with the last edge first. All descendants
of different list items must have distinct paths, including template
sites written with the very same source text. -/

def separated (a b : List Nat) := ∀ left right : List Nat, left ++ a ≠ right ++ b

def locate (n : Node) : List Nat → Option Node
  | [] => some n
  | i :: rest => n.children[i]?.bind (fun k => locate k rest)

theorem Focus.location (p : Focus c nt x path tail s) :
    ∃ relative, s.path = relative ++ path ∧ locate x relative.reverse = some s.tree ∧
      ∃ k ∈ leaves, s.tree.symbol = some k := by
  induction p with
  | leaf m => exact ⟨[],rfl,rfl,_,m,rfl⟩
  | next _ _ _ ih =>
    obtain ⟨a,addr,found,tag⟩ := ih
    refine ⟨a ++ [0],by rw [List.append_assoc]; exact addr,?_,tag⟩
    rw [List.reverse_append]
    exact found

theorem Order.location (p : Order c x path tail sites) (member : s ∈ sites) :
    ∃ relative, s.path = relative ++ path ∧ locate x relative.reverse = some s.tree ∧
      ∃ k ∈ leaves, s.tree.symbol = some k := by
  induction p with
  | first item =>
    cases List.mem_singleton.mp member
    obtain ⟨a,addr,found,tag⟩ := item.location
    refine ⟨a ++ [0],by rw [List.append_assoc]; exact addr,?_,tag⟩
    rw [List.reverse_append]
    exact found
  | more prior item ih =>
    rcases List.mem_append.mp member with left|right
    · obtain ⟨a,addr,found,tag⟩ := ih left
      refine ⟨a ++ [0],by rw [List.append_assoc]; exact addr,?_,tag⟩
      rw [List.reverse_append]
      exact found
    · cases List.mem_singleton.mp right
      obtain ⟨a,addr,found,tag⟩ := item.location
      refine ⟨a ++ [1],by rw [List.append_assoc]; exact addr,?_,tag⟩
      rw [List.reverse_append]
      exact found

theorem siblings (a b path : List Nat) : separated (a ++ 0 :: path) (b ++ 1 :: path) := by
  intro left right eq
  have prior : (left ++ a) ++ [0] = (right ++ b) ++ [1] :=
    List.append_cancel_right (bs := path) (by simpa only [List.append_assoc,List.singleton_append] using eq)
  have wrong := congrArg List.getLast? prior
  simp at wrong

theorem Order.distinct (p : Order c x path tail sites) :
    (sites.map Site.path).Pairwise separated := by
  induction p with
  | first => simp
  | more prior item ih =>
    rw [List.map_append,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_singleton.mp hb with rfl
    obtain ⟨pa,left,_⟩ := prior.location mem
    obtain ⟨pb,right,_⟩ := item.location
    rw [left,right]
    exact siblings pa pb _

theorem Order.nodup (p : Order c x path tail sites) : (sites.map Site.path).Nodup :=
  p.distinct.imp fun sep => sep [] []

end Ecma262.Runtime.StatementAudit
