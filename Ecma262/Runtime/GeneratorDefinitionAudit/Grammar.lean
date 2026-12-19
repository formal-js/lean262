module

public import Ecma262.Grammar.Generators
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorDefinitionAudit
open Grammar Grammar.ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Kind where
  asynchronous : Bool
  declaration : Bool

def Kind.goal (k : Kind) : NT :=
  if k.asynchronous then
    if k.declaration then .AsyncGeneratorDeclaration else .AsyncGeneratorExpression
  else if k.declaration then .GeneratorDeclaration else .GeneratorExpression

def Kind.body (k : Kind) : NT := if k.asynchronous then .AsyncGeneratorBody else .GeneratorBody
def Kind.form (k : Kind) (name : Option Node) : GeneratorForm :=
  if k.declaration then .declaration name else .expression name

/-- A projection retaining exactly the nonterminal operands in grammar
order. A declaration may omit its name only with the Default parameter. -/
inductive Shape (k : Kind) : Node → Prop
  | named (tags : xs.filterMap Node.symbol = [.BindingIdentifier,.FormalParameters,k.body]) :
    Shape k (.production k.goal ts env xs)
  | unnamed (tags : xs.filterMap Node.symbol = [.FormalParameters,k.body])
      (allowed : k.declaration = true → env .Default = true) :
    Shape k (.production k.goal ts env xs)

variable {k : Kind} {node : Node}

private def signatures : List Atom → List (List NT)
  | [] => [[]]
  | .call nt _ :: xs | .token nt _ :: xs => (signatures xs).map (nt :: ·)
  | .opt a :: xs => signatures xs ++ signatures (a::xs)
  | .chars _ :: xs | .word _ :: xs | .char _ :: xs | .noLT :: xs | .look _ _ :: xs => signatures xs
termination_by xs => sizeOf xs
decreasing_by all_goals simp <;> omega

private theorem projected (d : Derivation c g ρ atoms ts rest) :
    d.forest.filterMap Node.symbol ∈ signatures atoms := by
  induction d with
  | done => simp [Derivation.forest,signatures]
  | skip _ ih => rw [signatures]; exact List.mem_append_left _ ih
  | take _ ih => rw [signatures]; exact List.mem_append_right _ ih
  | call _ _ _ _ _ _ ih | token _ _ _ ih =>
    rw [signatures]
    exact List.mem_map.mpr ⟨_,ih,rfl⟩
  | word _ _ ih | chars _ _ ih | char _ _ ih | look _ _ ih | noLT _ _ ih =>
    rw [signatures]
    exact ih

theorem generated (k : Kind) (d : Parse c k.goal args ts) : Shape k (root d) := by
  cases d with
  | call rule enabled sub _ more =>
    cases more
    change Shape k (.production k.goal _ _ sub.forest)
    have tags := projected sub
    rcases k with ⟨_|_,_|_⟩
    · change _ ∈ rulesGeneratorExpression at rule
      simp only [rulesGeneratorExpression,List.mem_singleton] at rule
      cases rule
      simp only [signatures,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at tags
      exact tags.elim (fun t => .unnamed t (by intro;contradiction)) (fun t => .named t)
    · change _ ∈ rulesGeneratorDeclaration at rule
      simp only [rulesGeneratorDeclaration,List.mem_cons,List.not_mem_nil,or_false] at rule
      rcases rule with rfl|rfl
      · exact .named (by simpa only [signatures,List.map_cons,List.map_nil,List.mem_singleton] using! tags)
      · exact .unnamed (by simpa only [signatures,List.map_cons,List.map_nil,List.mem_singleton] using! tags)
          (fun _ => enabled _ _ (.head _))
    · change _ ∈ rulesAsyncGeneratorExpression at rule
      simp only [rulesAsyncGeneratorExpression,List.mem_singleton] at rule
      cases rule
      simp only [signatures,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at tags
      exact tags.elim (fun t => .unnamed t (by intro;contradiction)) (fun t => .named t)
    · change _ ∈ rulesAsyncGeneratorDeclaration at rule
      simp only [rulesAsyncGeneratorDeclaration,List.mem_cons,List.not_mem_nil,or_false] at rule
      rcases rule with rfl|rfl
      · exact .named (by simpa only [signatures,List.map_cons,List.map_nil,List.mem_singleton] using! tags)
      · exact .unnamed (by simpa only [signatures,List.map_cons,List.map_nil,List.mem_singleton] using! tags)
          (fun _ => enabled _ _ (.head _))

private theorem preserve (d : RefinesChildren c xs ys) :
    xs.filterMap Node.symbol = ys.filterMap Node.symbol := by
  cases d with
  | nil => rfl
  | cons step sub => simp only [List.filterMap_cons,step.symbol,preserve sub]

private theorem children (d : Refines c (.production k.goal ts ρ xs) y) :
    ∃ ys, y = .production k.goal ts ρ ys ∧ xs.filterMap Node.symbol = ys.filterMap Node.symbol := by
  rcases k with ⟨_|_,_|_⟩
  all_goals
    simp only [Kind.goal,↓reduceIte,Bool.false_eq_true] at d ⊢
    cases d with
    | unchanged => exact ⟨_,rfl,rfl⟩
    | production sub => exact ⟨_,rfl,preserve sub⟩
    | assignment _ _ whereUsed => simp [Supplemental.assignmentContext] at whereUsed

private theorem restored (xs : List Node) (marks : List Bool) (acc : List Node) :
    ((xs.zip (xs.map fun n => fun m => restoreSpans m n)).foldl
      (fun (rest,rev) (child,walk) => (rest.drop child.span.length,walk rest :: rev))
      (marks,acc)).2.reverse.filterMap Node.symbol =
      acc.reverse.filterMap Node.symbol ++ xs.filterMap Node.symbol := by
  have tag (n : Node) (m : List Bool) : (restoreSpans m n).symbol = n.symbol := by
    cases n <;> rfl
  induction xs generalizing marks acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons,ih,List.reverse_cons,
      List.filterMap_append,List.filterMap_cons,tag,List.filterMap_nil,List.append_assoc]
    cases x.symbol <;> simp

theorem Shape.refine (shape : Shape k node) (d : Refines c node y) (marks : List Bool) :
    Shape k (restoreSpans marks y) := by
  cases shape with
  | named tags | unnamed tags =>
    obtain ⟨ys,rfl,equal⟩ := children d
    unfold restoreSpans
    rw [Node.fold,Supplemental.fold_children]
    first
    | exact .named ((restored ys marks []).trans (equal.symm.trans tags))
    | exact .unnamed ((restored ys marks []).trans (equal.symm.trans tags)) (by assumption)

theorem fromText (k : Kind) (d : RefinedText c k.goal args src node) : Shape k node := by
  cases d with
  | parsed _ p _ full => exact (generated k p).refine full.refines _

structure Parts where
  binding : Option Node
  params : Node
  body : Node

def Parts.generator (p : Parts) (k : Kind) : GeneratorDefinition :=
  ⟨k.form p.binding,k.asynchronous,p.params,p.body⟩

inductive Layout (k : Kind) : Node → Parts → Prop
  | named (nodes : xs.filter (·.symbol.isSome) = [name,params,body])
      (id : name.symbol = some .BindingIdentifier)
      (ps : params.symbol = some .FormalParameters) (result : body.symbol = some k.body) :
    Layout k (.production k.goal ts env xs) ⟨some name,params,body⟩
  | unnamed (nodes : xs.filter (·.symbol.isSome) = [params,body])
      (ps : params.symbol = some .FormalParameters) (result : body.symbol = some k.body)
      (allowed : k.declaration = true → env .Default = true) :
    Layout k (.production k.goal ts env xs) ⟨none,params,body⟩

private theorem tagged (xs : List Node) :
    (xs.filter (·.symbol.isSome)).map Node.symbol = (xs.filterMap Node.symbol).map some := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons,List.filterMap_cons]
    cases h : x.symbol <;> simp [ih,h]

theorem Shape.layout (shape : Shape k node) : ∃ p, Layout k node p := by
  cases shape with
  | @named _ _ xs tags =>
    have eq := tagged xs
    rw [tags] at eq
    cases h : xs.filter (·.symbol.isSome) with
    | nil => rw [h] at eq; contradiction
    | cons a rest =>
      rw [h] at eq
      rcases rest with _ | ⟨b,_|⟨c,_|_⟩⟩ <;> simp only [List.map_cons,List.map_nil,List.cons.injEq,
        reduceCtorEq,and_true,and_false] at eq
      all_goals first | contradiction | exact ⟨_,.named h eq.1 eq.2.1 eq.2.2⟩
  | @unnamed _ _ xs tags allowed =>
    have eq := tagged xs
    rw [tags] at eq
    cases h : xs.filter (·.symbol.isSome) with
    | nil => rw [h] at eq; contradiction
    | cons a rest =>
      rw [h] at eq
      rcases rest with _ | ⟨b,_|_⟩ <;> simp only [List.map_cons,List.map_nil,List.cons.injEq,
        reduceCtorEq,and_true,and_false] at eq
      all_goals first | contradiction | exact ⟨_,.unnamed h eq.1 eq.2 allowed⟩

end Ecma262.Runtime.GeneratorDefinitionAudit
