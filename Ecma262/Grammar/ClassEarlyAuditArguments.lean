module

public import Ecma262.Grammar.ClassEarlyAuditPrivate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ClassEarlyAudit
open Classes
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- Edges followed by ContainsArguments are deliberately different from
Contains. In particular arrows do not introduce their own arguments
binding, and parameter default values are visited in arrows, but not in
methods. Computed names are still in the surrounding lexical region. -/
inductive Edge where
  | stop | identifier | anyChild | nameOnly

def edges : Node → Edge
  | .production .IdentifierReference _ _ [.production .Identifier ..] => .identifier
  | .production .MethodDefinition _ _ [_] => .anyChild
  | .production .MethodDefinition .. | .production .GeneratorMethod ..
  | .production .AsyncMethod .. | .production .AsyncGeneratorMethod .. => .nameOnly
  | .production k .. => if Contains.ordinaryOrGenerator k then .stop else .anyChild
  | _ => .stop

inductive Ref : Node → Prop where
  | identifier {x : Node} (tag : edges x = .identifier)
      (name : identifierStringValue x = some argumentsName) : Ref x
  | child {x y : Node} (tag : edges x = .anyChild) (mem : y ∈ x.children)
      (sub : Ref y) : Ref x
  | computed {x y : Node} (tag : edges x = .nameOnly) (mem : y ∈ x.children)
      (key : y.symbol = some .ClassElementName) (sub : Ref y) : Ref x

private theorem one (x : Node) :
    containsArguments x = (match edges x with
    | .stop => false
    | .identifier => identifierStringValue x == some argumentsName
    | .anyChild => x.children.any containsArguments
    | .nameOnly => x.children.any fun y =>
        y.symbol == some .ClassElementName && containsArguments y) := by
  have plain (xs : List Node) :
      (xs.map containsArguments).any id = xs.any containsArguments := by simp [List.any_map]
  have key (xs : List Node) :
      (xs.zip (xs.map containsArguments)).any (fun (c,found) =>
        c.symbol == some .ClassElementName && found) =
      xs.any (fun y => y.symbol == some .ClassElementName && containsArguments y) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.zip_cons_cons,List.any_cons,ih]
  have fallback (k : NT) (xs : List Node) (x : Node) :
      (!Contains.ordinaryOrGenerator k && (xs.map containsArguments).any id) =
      (match (if Contains.ordinaryOrGenerator k then Edge.stop else .anyChild) with
      | .stop => false
      | .identifier => identifierStringValue x == some argumentsName
      | .anyChild => xs.any containsArguments
      | .nameOnly => xs.any fun y =>
        y.symbol == some .ClassElementName && containsArguments y) := by
    cases Contains.ordinaryOrGenerator k <;> simp [plain]
  cases x with
  | terminal | token => rfl
  | production k ts ρ xs =>
    conv => lhs; unfold containsArguments; rw [Node.fold,Supplemental.fold_children]
    split
    · rename_i eq; cases eq; rfl
    · rename_i eq; cases eq; exact plain _
    · rename_i single eq
      cases eq
      have tag : edges (.production .MethodDefinition ts ρ xs) = .nameOnly := by
        rcases xs with _|⟨y,_|⟨z,rest⟩⟩
        · rfl
        · exact (single y rfl).elim
        · rfl
      rw [tag]; exact key _
    · rename_i eq; cases eq; exact key _
    · rename_i eq; cases eq; exact key _
    · rename_i eq; cases eq; exact key _
    · rename_i nref _ nm ng na nag eq
      cases eq
      have tag : edges (.production k ts ρ xs) =
          if Contains.ordinaryOrGenerator k then .stop else .anyChild := by
        unfold edges
        split <;> first | contradiction | skip
        all_goals rename_i eq; first | cases eq | exact (eq k ts ρ xs rfl).elim
        all_goals first | contradiction | rfl | exact (nref _ _ _ rfl rfl).elim
      rw [tag]
      exact fallback k xs (.production k ts ρ xs)
    · rename_i impossible; exact (impossible k ts ρ xs rfl).elim

theorem arguments_iff (x : Node) : containsArguments x = true ↔ Ref x := by
  induction x using Supplemental.childrenInduction with
  | step x ih =>
    rw [one]
    constructor
    · split
      · intro bad; contradiction
      · intro name; exact .identifier ‹_› (beq_iff_eq.mp name)
      · intro hit
        obtain ⟨y,m,yes⟩ := List.any_eq_true.mp hit
        exact .child ‹_› m ((ih y m).mp yes)
      · intro hit
        obtain ⟨y,m,yes⟩ := List.any_eq_true.mp hit
        obtain ⟨key,yes⟩ := Bool.and_eq_true_iff.mp yes
        exact .computed ‹_› m (beq_iff_eq.mp key) ((ih y m).mp yes)
    · intro found
      cases found with
      | identifier tag name => simp [tag,name]
      | child tag mem sub => rw [tag]; exact List.any_eq_true.mpr ⟨_,mem,(ih _ mem).mpr sub⟩
      | computed tag mem key sub =>
        rw [tag]
        exact List.any_eq_true.mpr ⟨_,mem,Bool.and_eq_true_iff.mpr
          ⟨beq_iff_eq.mpr key,(ih _ mem).mpr sub⟩⟩

end Ecma262.Grammar.ClassEarlyAudit
