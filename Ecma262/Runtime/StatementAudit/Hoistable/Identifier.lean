module

public import Ecma262.Runtime.SourceAgreement.Shape
public import Ecma262.Runtime.DeclarationAudit.Identifier
public import Ecma262.Runtime.StrictMode.Traversal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable
open Grammar ASI SourceAgreement AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def Mask (ms : List Bool) (ts : Stream) :=
  ∀ (i : Nat) t, ms[i]? = some true → ts[i]? = some t → t = semi

private theorem mask (d : Steps c goal args before src ts ms rs) : Mask ms ts := by
  induction d with
  | finish => simp [Mask]
  | eof => intro i t; cases i <;> simp; exact Eq.symm
  | copy _ _ ih =>
    intro i t; cases i with
    | zero => simp
    | succ i => exact ih i t
  | insert _ _ ih =>
    intro i t; cases i with
    | zero => simp; exact Eq.symm
    | succ i => cases i with
      | zero => simp
      | succ i => exact ih i t

private theorem Mask.split {ms : List Bool} {xs ys : Stream} (h : Mask ms (xs ++ ys)) :
    Mask ms xs ∧ Mask (ms.drop xs.length) ys := by
  constructor
  · intro i t atI hit
    exact h _ _ atI (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit])
  · intro i t atI hit
    rw [List.getElem?_drop] at atI
    exact h _ _ atI (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hit])

private theorem Mask.fixed {ms : List Bool} {xs : Stream} (h : Mask ms xs) (no : semi ∉ xs) :
    written ms xs = xs := by
  induction xs generalizing ms with
  | nil => cases ms <;> rfl
  | cons t ts ih =>
    cases ms with
    | nil => rfl
    | cons b ms =>
      cases b
      · exact congrArg (t :: ·) (ih (fun i => h (i+1)) (fun mem => no (.tail _ mem)))
      · exact False.elim (no (by rw [←h 0 t rfl rfl]; exact .head _))

/-- Single terminal productions whose spelling contains no semicolon
retain their entire span, including under ASI and cover reparsing. -/
private inductive Intact : Node → Prop
  | terminal : Intact (.terminal ts)
  | token (children : ∀ x ∈ xs, Intact x) : Intact (.token k t xs)
  | prod (same : ∀ u, xs = [.terminal u] → semi ∉ u → ts = u)
      (children : ∀ x ∈ xs, Intact x) : Intact (.production k ts ρ xs)

private theorem untouched (ok : Spanned x) : Intact x := by
  induction ok with
  | terminal => exact .terminal
  | token _ _ ih => exact .token ih
  | production span _ ih =>
    exact .prod (by rintro u rfl _; simpa [Node.span] using span.symm) ih

private def children (ms : List Bool) : List Node → List Node
  | [] => []
  | x::xs => restoreSpans ms x :: children (ms.drop x.span.length) xs

private theorem fold (xs : List Node) (ms : List Bool) (rev : List Node) :
    ((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (ms,rev)).2.reverse = rev.reverse ++ children ms xs := by
  induction xs generalizing ms rev with
  | nil => simp [children]
  | cons x xs ih => simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons]; rw [ih]; simp [children]

private theorem every (xs : List Node) (ms : List Bool) (h : Mask ms (xs.flatMap Node.span))
    (ih : ∀ x ∈ xs, ∀ m, Mask m x.span → Intact (restoreSpans m x)) :
    ∀ x ∈ children ms xs, Intact x := by
  induction xs generalizing ms with
  | nil => simp [children]
  | cons x xs tail =>
    rw [List.flatMap_cons] at h
    rw [children,List.forall_mem_cons]
    exact ⟨ih _ (.head _) _ h.split.1,tail _ h.split.2 (fun y m => ih y (.tail _ m))⟩

private theorem restored (ok : Spanned x) (ms : List Bool) (h : Mask ms x.span) :
    Intact (restoreSpans ms x) := by
  induction ok generalizing ms with
  | terminal => exact .terminal
  | token _ each => exact .token (fun _ m => untouched (each _ m))
  | @production ts xs k ρ span _ ih =>
    subst ts
    have eq : restoreSpans ms (.production k (xs.flatMap Node.span) ρ xs) =
        .production k (written ms (xs.flatMap Node.span)) ρ (children ms xs) := by
      unfold restoreSpans
      rw [Node.fold,Supplemental.fold_children]
      exact congrArg (Node.production k _ ρ) (fold xs ms [])
    rw [eq]
    refine .prod ?_ (every xs ms h ih)
    intro u same no
    rcases xs with _|⟨x,_|⟨_,_⟩⟩ <;> try simp [children] at same
    cases x <;> cases same
    simp only [Node.span,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h ⊢
    exact h.fixed no

private theorem Intact.at_path (ok : Intact n) (found : occurrence n path = some x) : Intact x := by
  induction path generalizing n with
  | nil => cases found; exact ok
  | cons i rest ih =>
    cases slot : n.children[i]? with
    | none => simp [occurrence,slot] at found
    | some child =>
      simp only [occurrence,slot] at found
      apply ih _ found
      have mem := List.mem_of_getElem? slot
      cases ok with
      | terminal => contradiction
      | token each | prod _ each => exact each _ mem

private theorem intact (parsed : RefinedText c goal args src n) : Intact n := by
  cases parsed with
  | parsed _ p d complete =>
    have span := complete.refines.span.symm.trans (root_span p)
    exact restored ((spanned_root p).refines complete.refines) _ (by rw [span]; exact mask d)

private theorem no_semi {ts : Stream} (no : 59 ∉ (Node.terminal ts).text) : semi ∉ ts := by
  intro mem
  exact no (List.mem_flatMap.mpr ⟨semi,mem,.head _⟩)

/-- BoundNames agrees with the runtime's identifier decoder at any
binding occurrence. The proof uses the actual ASI steps for the two
keyword alternatives, even when other spans contain virtual tokens. -/
theorem id_same (parsed : RefinedText c goal args src n)
    (found : occurrence n path = some x) (tag : x.symbol = some .BindingIdentifier)
    (bound : boundNames x = .ok names) :
    ∃ name, names = [name] ∧ identifierStringValue x = some name := by
  have clean := (intact parsed).at_path found
  cases x with
  | terminal => contradiction
  | token => contradiction
  | production nt ts ρ xs =>
    cases tag
    change Declarations.identifierNames _ = _ at bound
    unfold Declarations.identifierNames at bound
    split at bound
    · rename_i span env tok eq
      cases eq
      cases dec : ModuleNames.identifier tok with
      | error => rw [dec] at bound; contradiction
      | ok id =>
        rw [dec] at bound
        cases bound
        exact ⟨id,rfl,DeclarationAudit.id_same (ρ := ρ) (ts := span ++ [])
          (children := [.production .Identifier span env [tok]]) rfl (by
            change (do return [← ModuleNames.identifier tok] : ModuleResult (List JSString)) = _
            rw [dec]; rfl)⟩
    · rename_i word eq
      cases eq
      cases clean with
      | prod same _ =>
        split at bound <;> try contradiction
        all_goals
          rename_i spelling
          have hit := same _ rfl (no_semi (by rw [spelling]; decide))
          cases bound
          refine ⟨_,rfl,?_⟩
          subst ts
          change (show Option JSString from do
            fromUnits ((← (Node.terminal word).text.mapM asPoint).flatMap UTF16.encode)) = _
          rw [spelling]
          rfl
    · contradiction

end Ecma262.Runtime.StatementAudit.Hoistable
