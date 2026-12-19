module

public import Ecma262.Runtime.SourceAgreement.Trees

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement

open Grammar Grammar.ASI

/-- Record the parse structure and parameter values, without storing any
source text, trivia, token boundaries, or production spans. Lexical
terminals can be several code points, so retain their widths. -/
inductive Shape where
  | terminal (width : Nat)
  | token (nt : NT) (children : List Shape)
  | production (nt : NT) (active : List Param) (children : List Shape)

def parameters (env : Env) :=
  [Param.Await,.Default,.Extended,.In,.NamedCaptureGroups,.Pattern,.Return,
    .Sep,.Tagged,.UnicodeMode,.UnicodeSetsMode,.Using,.Yield].filter env

theorem parameters_injective (h : parameters a = parameters b) : a = b := by
  funext p
  have h₁ : (p ∈ parameters a) ↔ (p ∈ parameters b) := by rw [h]
  have full : p ∈ [Param.Await,.Default,.Extended,.In,.NamedCaptureGroups,.Pattern,.Return,
      .Sep,.Tagged,.UnicodeMode,.UnicodeSetsMode,.Using,.Yield] := by cases p <;> decide
  apply Bool.eq_iff_iff.mpr
  simpa only [parameters,List.mem_filter,full,true_and] using h₁

def shape (tree : Node) : Shape :=
  tree.fold fun n below => match n with
    | .terminal ts => .terminal ts.length
    | .token nt .. => .token nt below
    | .production nt _ e _ => .production nt (parameters e) below

theorem shape_terminal (ts : Stream) : shape (.terminal ts) = .terminal ts.length := rfl
theorem shape_token (nt : NT) (t : Token) (ns : List Node) :
    shape (.token nt t ns) = .token nt (ns.map shape) := by
  unfold shape; rw [Node.fold,Supplemental.fold_children]

theorem shape_production (nt : NT) (ts : Stream) (e : Env) (ns : List Node) :
    shape (.production nt ts e ns) = .production nt (parameters e) (ns.map shape) := by
  unfold shape; rw [Node.fold,Supplemental.fold_children]

/-- Exact concatenation of the immediate children, with the change
of alphabet at lexical tokens. This holds before deleting inserted
semicolons from syntax-level production spans. -/
inductive Spanned : Node → Prop
  | terminal : Spanned (.terminal ts)
  | token (lex : xs.flatMap Node.span = input t.text) (below : ∀ x ∈ xs, Spanned x) :
      Spanned (.token nt t xs)
  | production (span : xs.flatMap Node.span = ts) (below : ∀ x ∈ xs, Spanned x) :
      Spanned (.production nt ts env xs)

theorem forest_spanned (d : Derivation c g ρ body ts rest) :
    ∀ x ∈ d.forest, Spanned x := by
  induction d with
  | done => simp [Derivation.forest]
  | word _ _ ih | char _ _ ih | chars _ _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact .terminal
    exact ih x m
  | noLT _ _ ih | look _ _ ih | skip _ ih | take _ ih => exact ih
  | call _ _ sub _ _ inner tail =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact .production (List.append_cancel_right sub.forest_span) inner
    exact tail x m
  | token sub _ inner tail =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact .token (by simpa using sub.forest_span) inner
    exact tail x m

theorem spanned_root (p : Parse c goal args ts) : Spanned (root p) := by
  cases p with
  | call _ _ sub _ done =>
    cases done
    exact .production (by simpa using sub.forest_span) (forest_spanned sub)


mutual

def Shape.width : Shape → Nat
  | .terminal n => n
  | .token .. => 1
  | .production _ _ children => widths children
termination_by structural s => s

def Shape.widths : List Shape → Nat
  | [] => 0
  | x :: xs => x.width + widths xs
termination_by structural xs => xs

end

private theorem widths_eq {xs : List Node} (each : ∀ x ∈ xs, (shape x).width = x.span.length) :
    Shape.widths (xs.map shape) = (xs.flatMap Node.span).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Shape.widths,List.flatMap_cons,List.length_append,ih (fun _ m => each _ (.tail _ m)),
      each x (.head _)]

theorem Spanned.width (ok : Spanned x) : (shape x).width = x.span.length := by
  induction ok with
  | terminal => rfl
  | token => rfl
  | production span _ ih =>
    rw [shape_production,Shape.width,widths_eq ih,span,Node.span]

private theorem child_eq (xs ys : List Node) (a : ∀ x ∈ xs, Spanned x)
    (b : ∀ y ∈ ys, Spanned y)
    (ih : ∀ x ∈ xs, ∀ {y}, Spanned y → shape x = shape y → x.span = y.span → x = y)
    (same : xs.map shape = ys.map shape)
    (span : xs.flatMap Node.span = ys.flatMap Node.span) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs tail =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,rest⟩ := List.cons.inj same
      have hx := a x (.head _)
      have hy := b y (.head _)
      have len : x.span.length = y.span.length := by rw [←hx.width,head,hy.width]
      rw [List.flatMap_cons,List.flatMap_cons] at span
      have h := congrArg (List.take x.span.length) span
      rw [List.take_left,len,List.take_left] at h
      cases ih x (.head _) hy head h
      exact congrArg (_ :: ·) (tail _ (fun _ m => a _ (.tail _ m))
        (fun _ m => b _ (.tail _ m)) (fun _ m => ih _ (.tail _ m))
        rest (List.append_cancel_left span))

theorem Spanned.eq_of_shape (ok : Spanned x) (other : Spanned y)
    (same : shape x = shape y) (span : x.span = y.span) : x = y := by
  induction ok generalizing y with
  | terminal =>
    cases other <;> simp only [shape_terminal,shape_production,shape_token,Node.span] at same span
    all_goals first | contradiction | exact congrArg Node.terminal span
  | token lex below ih =>
    cases other <;> simp only [shape_terminal,shape_production,shape_token,Node.span] at same span
    all_goals try contradiction
    rename_i right kids
    cases List.cons.inj span |>.1
    obtain ⟨rfl,m⟩ := Shape.token.inj same
    cases child_eq _ _ below kids ih m (lex.trans right.symm)
    rfl
  | production left below ih =>
    cases other <;> simp only [shape_terminal,shape_production,shape_token,Node.span] at same span
    all_goals try contradiction
    rename_i right kids
    obtain ⟨rfl,e,m⟩ := Shape.production.inj same
    cases parameters_injective e
    cases child_eq _ _ below kids ih m (left.trans (span.trans right.symm))
    cases span
    rfl



private theorem transfer_span (r : Refines c (.production nt ts e xs) (.production nt ts e ys))
    (ok : Spanned (.production nt ts e xs))
    (sub : (∀ x ∈ xs, Spanned x) → ∀ y ∈ ys, Spanned y) :
    Spanned (.production nt ts e ys) := by
  cases ok with
  | production span each =>
    have h : xs.map Node.span = ys.map Node.span := r.childSpans
    exact .production (by rw [List.flatMap_def,←h,←List.flatMap_def,span]) (sub each)

theorem Spanned.refines (ok : Spanned tree) (step : Refines c tree out) : Spanned out := by
  induction step using Refines.rec (motive_2 := fun xs ys _ =>
      (∀ x ∈ xs, Spanned x) → ∀ y ∈ ys, Spanned y) with
  | unchanged => exact ok
  | production below ih => exact transfer_span (.production below) ok ih
  | grouping cover kind p sub ih | callMember cover kind p sub ih
  | awaitExpression cover kind p sub ih | arrow cover kind p sub ih =>
    first
    | apply transfer_span (.grouping cover kind p sub) ok
    | apply transfer_span (.callMember cover kind p sub) ok
    | apply transfer_span (.awaitExpression cover kind p sub) ok
    | apply transfer_span (.arrow cover kind p sub) ok
    intro _ x m; cases List.mem_singleton.mp m; exact ih (spanned_root p)
  | asyncArrow cover kind valid p sub body lead tail =>
    apply transfer_span (.asyncArrow cover kind valid p sub body) ok
    intro each
    simp only [List.forall_mem_cons] at each ⊢
    exact ⟨lead (spanned_root p),each.2.1,tail each.2.2.1,each.2.2.2⟩
  | awaitUsing cover kind p rest ih =>
    apply transfer_span (.awaitUsing cover kind p rest) ok
    intro each
    simp only [List.forall_mem_cons] at each ⊢
    exact ⟨spanned_root p,ih each.2.1,each.2.2⟩
  | assignment cover kind use p sub rest lead tail =>
    apply transfer_span (.assignment cover kind use p sub rest) ok
    intro each
    simp only [List.forall_mem_append,List.forall_mem_cons] at each ⊢
    exact ⟨each.1,lead (spanned_root p),tail each.2.2⟩
  | nil => rename_i h; cases h
  | cons _ _ a b =>
    rename_i each x m
    rcases List.mem_cons.mp m with rfl|m
    · exact a (each _ (.head _))
    · exact b (fun _ h => each _ (.tail _ h)) x m

private theorem restored_children (xs : List Node) (mask : List Bool) (rev : List Node)
    (ih : ∀ x ∈ xs, ∀ m, shape (restoreSpans m x) = shape x) :
    (((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (mask,rev)).2.reverse).map shape = rev.reverse.map shape ++ xs.map shape := by
  induction xs generalizing mask rev with
  | nil => simp
  | cons x xs tail =>
    simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons]
    rw [tail _ _ (fun _ m => ih _ (.tail _ m))]
    simp [ih x (.head _)]

theorem shape_restored (mask : List Bool) (tree : Node) :
    shape (restoreSpans mask tree) = shape tree := by
  induction tree using Supplemental.childrenInduction generalizing mask with
  | step x ih =>
    cases x with
    | terminal | token => rfl
    | production nt ts e xs =>
      unfold restoreSpans
      rw [Node.fold,Supplemental.fold_children,shape_production,shape_production]
      exact congrArg (Shape.production nt (parameters e)) (restored_children xs mask [] ih)

/-- On a single source there is no residual choice of text, widths of
nonterminals, or trivia for any production in a given syntax tree shape. -/
theorem shape_iff (syn : LexicalAudit.syntactic goal = true) (a : Text c goal args src x)
    (b : Text c goal args src y) : shape x = shape y ↔ x = y := by
  refine ⟨?_,fun eq => congrArg shape eq⟩
  cases a with
  | parsed lex p steps ref =>
    cases b with
    | parsed lex' p' steps' ref' =>
      obtain ⟨_,_,_,mask,span⟩ := LexicalDeterminism.unique_streams syn lex lex' p p' steps steps'
      rw [shape_restored,shape_restored]
      intro structureEq
      have same := ((spanned_root p).refines ref).eq_of_shape ((spanned_root p').refines ref')
        structureEq (by rw [←ref.span,←ref'.span,root_span,root_span,span])
      rw [same,mask]

mutual
def Shape.same : Shape → Shape → Bool
  | .terminal a,.terminal b => a == b
  | .token x xs,.token y ys => x == y && sameList xs ys
  | .production x a xs,.production y b ys => x == y && a == b && sameList xs ys
  | _,_ => false
termination_by structural s _ => s

def Shape.sameList : List Shape → List Shape → Bool
  | [],[] => true
  | x :: xs,y :: ys => x.same y && sameList xs ys
  | _,_ => false
termination_by structural xs _ => xs
end

theorem Shape.same_iff (x y : Shape) : x.same y = true ↔ x = y := by
  induction x using Shape.rec
      (motive_2 := fun xs => ∀ ys, Shape.sameList xs ys = true ↔ xs = ys) generalizing y with
  | terminal => cases y <;> simp [same]
  | token _ _ ih => cases y <;> simp [same,ih]
  | production _ _ _ ih => cases y <;> simp [same,ih,and_assoc]
  | nil => rename_i ys;cases ys <;> simp [sameList]
  | cons _ _ a b => rename_i ys;cases ys <;> simp [sameList,a,b]

instance : DecidableEq Shape := fun x y =>
  decidable_of_iff (x.same y = true) (Shape.same_iff x y)

end Ecma262.Runtime.SourceAgreement
