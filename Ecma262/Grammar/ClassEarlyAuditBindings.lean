module

public import Ecma262.Grammar.Classes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ClassEarlyAudit
open Classes
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def bindings (body : Node) : List Classes.Binding :=
  (classElements body).filterMap privateBinding

theorem bound_names {body : Node} (kind : body.symbol = some .ClassBody) :
    privateBoundIdentifiers body = (bindings body).map Binding.name := by
  simp only [privateBoundIdentifiers,kind,bindings,List.map_filterMap]
  congr 1
  funext x
  unfold privateBinding
  cases privateToken x with
  | none => rfl
  | some key => cases h : identifierStringValue key <;> simp [h]

/-- Exactly two declarations may occur at a repeated name, one accessor of
each kind at the same placement. Counts use PrivateBoundIdentifiers itself
and are independent of declaration order. -/
def Paired (names : List JSString) (bs : List Classes.Binding) : Prop :=
  ∀ s, 2 ≤ names.count s → names.count s = 2 ∧ ∃ static,
    Classes.Binding.mk s (some .getter) static ∈ bs ∧ Classes.Binding.mk s (some .setter) static ∈ bs

private def good (bs : List Classes.Binding) : Bool :=
  match bs with
  | [_] => true
  | [a,b] => a.isStatic == b.isStatic && a.access.isSome && b.access.isSome && a.access != b.access
  | _ => false

private theorem pair (s : JSString) (bs : List Classes.Binding)
    (names : ∀ b ∈ bs, b.name = s) (nonempty : bs ≠ []) :
    good bs = true ↔ (2 ≤ bs.length → bs.length = 2 ∧ ∃ static,
       Classes.Binding.mk s (some .getter) static ∈ bs ∧ Classes.Binding.mk s (some .setter) static ∈ bs) := by
  rcases bs with _|⟨a,_|⟨b,_|⟨c,rest⟩⟩⟩
  · contradiction
  · simp [good]
  · obtain ⟨a,ka,sa⟩ := a
    obtain ⟨b,kb,sb⟩ := b
    have ea : a = s := names _ (.head _)
    have eb : b = s := names _ (.tail _ (.head _))
    subst a b
    rcases ka with _|(_|_) <;> rcases kb with _|(_|_) <;>
      simp [good] <;> exact eq_comm
  · simp [good]

theorem bindings_iff (bs : List Classes.Binding) :
    validPrivateBindings bs = true ↔ Paired (bs.map Binding.name) bs := by
  have count (s : JSString) : (bs.map Binding.name).count s = (bs.filter (·.name == s)).length := by
    rw [List.count_eq_length_filter,List.filter_map,List.length_map]
    rfl
  have shape (s : JSString) (mem : s ∈ bs.map Binding.name) :
      good (bs.filter (·.name == s)) = true ↔
        (2 ≤ (bs.map Binding.name).count s →
          (bs.map Binding.name).count s = 2 ∧ ∃ static,
            Classes.Binding.mk s (some .getter) static ∈ bs ∧ Classes.Binding.mk s (some .setter) static ∈ bs) := by
    have names : ∀ b ∈ bs.filter (·.name == s), b.name = s :=
      fun b h => beq_iff_eq.mp (List.mem_filter.mp h).2
    have present : bs.filter (·.name == s) ≠ [] := by
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp mem
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨m,beq_self_eq_true _⟩)
    rw [pair s _ names present,count]
    simp [List.mem_filter]
  unfold validPrivateBindings
  rw [List.all_eq_true]
  constructor
  · intro h s many
    have mem := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) many)
    apply (shape s mem).mp _ many
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp mem
    exact h b m
  · intro h b mem
    exact (shape b.name (List.mem_map.mpr ⟨b,mem,rfl⟩)).mpr (h _)

theorem body_iff {body : Node} {choice : NumericText.Choice} {names : List JSString}
    (kind : body.symbol = some .ClassBody) (renders : PrototypePropertyNameList choice body names) :
    validClassBody body = true ↔
      names.count constructorName ≤ 1 ∧
      Paired (privateBoundIdentifiers body) (bindings body) ∧
      ∀ x ∈ classElements body, validClassElement x = true := by
  rw [bound_names kind,← bindings_iff]
  simp only [validClassBody,bindings,count_constructor renders,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,and_assoc]

end Ecma262.Grammar.ClassEarlyAudit
