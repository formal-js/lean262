module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic.Header
public import Ecma262.Runtime.StatementAudit.ForLoops.Classic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic
open Grammar ASI ScriptSyntax LoopAudit
open StatementAudit.ForLoops (Items position project)
open StatementAudit.Bindings (Retained Row)
open SourceAgreement.Localization Layouts

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {cfg : Config} {root x : Node} {ts us : Grammar.Stream}
    {ρ σ : Env} {xs ys rest : List Node} {path : List Nat} {tail : Bool}
    {i : Nat} {ss : List Slot} {ps : List Piece}

/-- Recover the generated row without the script-only restriction
that the grammar parameter Return must be off. -/
private theorem generated (raw : Retained cfg .ForStatement (.production .ForStatement ts ρ xs)) :
    ∃ row ∈ rows cfg .ForStatement, Row cfg row xs := by
  generalize eq : Node.production .ForStatement ts ρ xs = a at raw
  cases raw with
  | make lic step marks =>
    obtain ⟨rule,mem,_,_,d,eqRaw⟩ := lic
    obtain ⟨row,m,h⟩ := fits d (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule
      (show LexicalAudit.syntactic .ForStatement by rfl) mem)).1
    rw [eqRaw] at h
    refine ⟨row,List.mem_flatMap.mpr ⟨rule,mem,m⟩,?_⟩
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq; cases eq
      exact StatementAudit.Bindings.project h (StatementAudit.unchanged _) _
    | production below =>
      rw [LegacyAudit.production] at eq; cases eq
      exact StatementAudit.Bindings.project h below _
    | assignment _ _ context => simp [Supplemental.assignmentContext] at context

private theorem projected {atoms : List Atom} (row : Row cfg atoms xs) :
    xs.map position = atoms.map project := by
  induction row with
  | nil => rfl
  | word w _ ih => simp [position,project,w,ih]
  | token _ ih => simp [position,project,ih]
  | call _ _ ih => simp [position,project,ih]

theorem shape (raw : Retained cfg .ForStatement (.production .ForStatement ts ρ xs)) :
    ∃ head test inc, xs.map position = (forSlots head test inc).map some := by
  obtain ⟨row,mem,q⟩ := generated raw
  have m := List.mem_map_of_mem (f := List.map project) mem
  rw [← projected q] at m
  change xs.map position ∈ [Header.expression false,.expression true,.variables,.lexical].flatMap
    (fun h => [false,true].flatMap fun check =>
      [false,true].map fun inc => (forSlots h check inc).map some) at m
  obtain ⟨h,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨test,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨inc,_,eq⟩ := List.mem_map.mp m
  exact ⟨h,test,inc,eq.symm⟩

def Clean (p : Piece) : Prop :=
  ∀ b, p = .body b → blockVars b = b.variables

def Each (ctx : Context) (xs : List Node) (path : List Nat) (tail : Bool) (i : Nat) : Prop :=
  ∀ j nt us σ ys, xs[j]? = some (.production nt us σ ys) →
    ∃ p, compile ctx.realm ctx.opts (.production nt us σ ys) ((i+j)::path) ctx.cfg
          (tail && (nt == .Statement)) = .ok p ∧
      StatementAudit.ForLoops.Item ctx.realm ctx.opts ctx.cfg false (ForOfAudit.role (.call nt)) (.production nt us σ ys) p ∧
      Clean p

private def fromIndex (ctx : Context) (all xs : List Node) (path : List Nat) (tail : Bool) (i : Nat) :=
  ((Node.foldChildren (compileNode ctx.realm ctx.opts) xs).zipIdx i).mapM fun (f,j) =>
    f (j::path) ctx.cfg (Tail.child .ForStatement all j && tail)

private theorem translate (all : List Node) (slice : all.drop i = xs)
    (layout : xs.map position = ss.map some) (each : Each ctx xs path tail i) :
    ∃ ps, fromIndex ctx all xs path tail i = .ok ps ∧
      Items ctx.realm ctx.opts ctx.cfg false ss xs ps ∧ ∀ p ∈ ps, Clean p := by
  induction xs generalizing ss i with
  | nil =>
    cases ss <;> first | contradiction | exact ⟨[],rfl,.nil,by simp⟩
  | cons node xs ih =>
    cases ss with
    | nil => contradiction
    | cons front ss =>
      obtain ⟨head,more⟩ := List.cons.inj layout
      have later : Each ctx xs path tail (i+1) := by
        intro j nt a b rest m
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using each (j+1) nt a b rest m
      have drop : all.drop (i+1) = xs := by rw [← List.drop_drop,slice];rfl
      have lookup : all[i]? = some node := by
        have eq := congrArg List.head? slice
        simpa using eq
      obtain ⟨ps,done,items,clean⟩ := ih drop more later
      have row : ∃ p, compile ctx.realm ctx.opts node (i::path) ctx.cfg
          (Tail.child .ForStatement all i && tail) = .ok p ∧
          StatementAudit.ForLoops.Item ctx.realm ctx.opts ctx.cfg false front node p ∧ Clean p := by
        cases node with
        | token => contradiction
        | terminal t =>
          cases Option.some.inj head
          exact ⟨_,rfl,.word rfl,fun _ h => by contradiction⟩
        | production nt t env cs =>
          cases Option.some.inj head
          have flag : Tail.child .ForStatement all i = (nt == .Statement) := by
            simp [Tail.child,lookup,Node.symbol]
          rw [flag,Bool.and_comm]
          exact each 0 nt t env cs rfl
      obtain ⟨p,code,g,good⟩ := row
      refine ⟨p::ps,?_,.cons g items,?_⟩
      · unfold fromIndex at done ⊢
        unfold compile at code
        simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,code,done]
        rfl
      · intro v mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact good
        · exact clean v m

theorem parts (layout : xs.map position = ss.map some) (each : Each ctx xs path tail 0) :
    ∃ ps, pieces ctx.realm ctx.opts .ForStatement xs path ctx.cfg tail = .ok ps ∧
      Items ctx.realm ctx.opts ctx.cfg false ss xs ps ∧ ∀ p ∈ ps, Clean p := by
  obtain ⟨ps,done,items,clean⟩ := translate (i := 0) (xs := xs) xs rfl layout each
  refine ⟨ps,?_,items,clean⟩
  simp only [pieces,show (NT.ForStatement == NT.IfStatement) = false from rfl,
    Bool.false_eq_true,ite_false,bind_pure]
  exact done

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic
