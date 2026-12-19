module

public import Ecma262.Runtime.ModuleCoverage.For.Body

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.For
open Grammar ScriptSyntax SourceCode LoopAudit Declarations
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.ForLoops (classicShape enumerationShape classicParts enumerateParts)
open ExpressionCoverage (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {r : Realm} {opts : Options} {src : Source} {n x : Node} {k : NT}
    {ts us vs ws : Grammar.Stream} {ρ σ τ υ : Env} {xs ys : List Node}
    {path : List Nat} {close : Bool} {cfg : Config} {b : ScriptBody}

private def translate (r : Realm) (opts : Options) (cfg : Config)
    (path : List Nat) (i : Nat) (xs : List Node) : Syntax.Translation (List Piece) :=
  ((Node.foldChildren (compileNode r opts) xs).zipIdx i).mapM fun (f,j) =>
    f (j::path) cfg false

/-- The final loop child is compiled at its actual child index.
This preserves the semantic identification of the body when an
earlier lexical initializer is itself compiled to a body piece. -/
private theorem final_child {i : Nat} {ps : List Piece} {p : Piece}
    (done : translate r opts cfg path i (xs ++ [x]) = .ok ps)
    (last : ps.getLast? = some p) : ∃ j, compile r opts x (j::path) cfg false = .ok p := by
  induction xs generalizing i ps with
  | nil =>
    unfold translate at done
    simp only [List.nil_append,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil] at done
    cases eq : compile r opts x (i::path) cfg false with
    | error e => unfold compile at eq; rw [eq] at done; contradiction
    | ok v =>
      unfold compile at eq
      rw [eq] at done
      cases done; cases last
      exact ⟨i,eq⟩
  | cons y xs ih =>
    unfold translate at done
    simp only [List.cons_append,Node.foldChildren,List.zipIdx_cons,List.mapM_cons] at done
    cases eq : compile r opts y (i::path) cfg false <;> unfold compile at eq <;> rw [eq] at done
    · contradiction
    cases tail : translate r opts cfg path (i+1) (xs ++ [x]) with
    | error e => unfold translate at tail; rw [tail] at done; contradiction
    | ok vs =>
      have ne : vs ≠ [] := by
        intro empty
        subst vs
        have hit := tail
        cases xs <;>
          simp only [List.nil_append,List.cons_append,translate,Node.foldChildren,List.zipIdx_cons,
            List.mapM_cons,Bind.bind,Except.bind,pure,Except.pure] at hit <;>
          split at hit <;> try contradiction
        all_goals split at hit <;> cases hit
      unfold translate at tail
      rw [tail] at done
      cases done
      apply ih tail
      cases vs <;> first | contradiction | exact last

private def Plain (vs : List IR.VarDecl) := ∀ d ∈ vs, ∃ ns, d = IR.VarDecl.binding ns

private theorem last_plain {ps : List Piece}
    (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (done : pieces r opts k xs path (ModuleBody.cfg r) false = .ok ps)
    (child : xs.getLast? = some (.production .Statement us σ ys))
    (last : ps.getLast? = some (.body b))
    (bodies : ∀ ls α ns, Node.production .Statement ls α ns ∈ xs →
      While.Code r opts false (.production .Statement ls α ns)) :
    Plain b.variables := by
  have body := bodies _ _ _ (List.mem_of_getLast? child)
  obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp child
  have ne : (k == .IfStatement) = false := by rcases kind with rfl|rfl <;> rfl
  simp only [pieces,Bool.false_and,Bool.and_false,Bool.false_and,ne,Bool.false_eq_true,ite_false,bind_pure] at done
  obtain ⟨i,eq⟩ := final_child (xs := pre) (i := 0) (x := .production .Statement us σ ys)
    (cfg := ModuleBody.cfg r) (path := path) (r := r) (opts := opts) done last
  obtain ⟨_,_,code,_,exported,_⟩ := body (i::path)
  rw [code] at eq; cases eq
  exact exported.1

private theorem append {a b : List IR.VarDecl} (p : Plain a) (q : Plain b) : Plain (a ++ b) := by
  intro d mem
  rcases List.mem_append.mp mem with h|h
  · exact p d h
  · exact q d h

private theorem classic_vars (e : Initial) : Plain (e.vars cfg) := by
  intro d mem
  cases e <;> simp [Initial.vars,ScriptSyntax.variables] at mem
  obtain ⟨x,_,rfl⟩ := mem
  exact ⟨_,rfl⟩

private theorem enum_vars (t : ForOfAudit.Lhs) : Plain t.vars := by
  intro d mem
  cases t <;> simp [ForOfAudit.Lhs.vars] at mem
  all_goals exact ⟨_,mem⟩

/-- A loop may be nested in an enclosing lexical block. Its compile result
has no block declarations and all contributed variables are bindings. -/
theorem strong_loop (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (loc : Within n (.production k vs τ ys))
    (kind : k = .ForStatement ∨ k = .ForInOfStatement) (off : τ .Return = false)
    (bodies : ∀ ls α ns, Node.production .Statement ls α ns ∈ ys →
      While.Code r opts false (.production .Statement ls α ns)) (path : List Nat) :
    ∃ out ds, compile r opts (.production k vs τ ys) path (ModuleBody.cfg r) false =
      .ok (.body out) ∧ namesOnly (.production k vs τ ys) ds ∧ While.Exported ds out.variables ∧
      blockDecls out = [] ∧ Good out := by
  have raw := origin ok loc off kind
  obtain ⟨out,code,⟨ds,scope,names⟩,lex,br,ct,_⟩ := loop ok raw loc kind supply bodies path
  suffices Plain out.variables ∧ out.blockScope = none by
    have clean : While.Exported ds out.variables := ⟨this.1,names⟩
    exact ⟨out,ds,code,scope,clean,clean.clean lex this.2,br,ct⟩
  have valid := checked ok loc
  have actual := each (path := path) ok raw loc kind supply bodies
  rw [standard raw kind] at actual
  rcases kind with rfl|rfl
  · obtain ⟨head,test,inc,form⟩ := classicShape raw
    obtain ⟨_,parts,items⟩ := StatementAudit.ForLoops.compiled (.inl rfl) form actual
    obtain ⟨f,l,first,init,_,a,_,u,_,semi,rp,t,e,ns,part,rfl,rfl,_⟩ := classicParts items
    have plain : Plain part.variables := by
      apply last_plain (us := t) (σ := e) (ys := ns) (.inl rfl) parts _ _ bodies
      · simp only [StatementAudit.ForLoops.Content,List.getLast?_cons,List.getLast?_append]
        rfl
      · rw [forParts,List.getLast?_append]; rfl
    rw [compile_for valid.valid parts] at code
    split at code
    · contradiction
    · cases code
      exact ⟨append (classic_vars init) plain,rfl⟩
  · rcases enumerationShape raw with ⟨mode,form,shape⟩|⟨_,bad,_⟩
    · obtain ⟨_,parts,items⟩ := StatementAudit.ForLoops.compiled (.inr rfl) shape actual
      obtain ⟨f,first,head,lhs,vs,op,u,a,zs,z,rp,t,e,ns,part,rfl,rfl,_⟩ := enumerateParts items
      have plain : Plain part.variables := by
        apply last_plain (us := t) (σ := e) (ys := ns) (.inr rfl) parts _ _ bodies
        · simp only [List.getLast?_cons,List.getLast?_append]
          rfl
        · simp only [ForOfAudit.parts,List.getLast?_cons,List.getLast?_append]
          rfl
      rw [ForOfAudit.compile_standard valid.expr valid.valid parts] at code
      split at code
      · contradiction
      · cases code
        exact ⟨append (enum_vars lhs) plain,rfl⟩
    · contradiction

theorem nested (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (loc : Within n (.production k vs τ ys))
    (kind : k = .ForStatement ∨ k = .ForInOfStatement) (off : τ .Return = false)
    (bodies : ∀ ls α ns, Node.production .Statement ls α ns ∈ ys →
      While.Code r opts false (.production .Statement ls α ns)) :
    While.Code r opts close (While.iterate ts ρ us σ ws υ (.production k vs τ ys)) := by
  intro path
  obtain ⟨out,ds,run,sc,exp,nolex,good⟩ := strong_loop ok supply loc kind off bodies (0::0::0::path)
  refine ⟨out,ds,?_,?_,exp,nolex,fun _ => good⟩
  · unfold While.iterate
    rw [compile_wrapper (by decide),compile_wrapper (by decide),compile_wrapper (by decide)]
    exact run
  · unfold namesOnly at *
    rcases kind with rfl|rfl
    all_goals
      change (do return Scopes.same (← Declarations.scopes _).normal.onlyVars : Declarations.Result) = _
      erw [sc]; rfl

private theorem strongFallback (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (loc : Within n (.production .Statement ts ρ xs))
    (test : (!close && While.shape false (.production .Statement ts ρ xs)) = true) :
    While.Code r opts close (.production .Statement ts ρ xs) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
  obtain ⟨rfl,pass⟩ := test
  exact While.compiled ok supply loc pass

theorem strong {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {close : Bool}
    (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (loc : Within n (.production .Statement ts ρ xs))
    (test : shape close (.production .Statement ts ρ xs) = true) :
    While.Code r opts close (.production .Statement ts ρ xs) := by
  rw [shape.eq_def] at test
  split at test
  · rename_i us σ ws υ k vs τ ys eq
    cases eq
    split at test
    · rename_i kind
      simp only [Bool.or_eq_true,beq_iff_eq] at kind
      obtain ⟨off,inside⟩ := Bool.and_eq_true_iff.mp test
      have sub : Within n (.production k vs τ ys) := loc.trans ⟨[0,0,0],rfl⟩
      refine nested ok supply sub kind (by simpa using off) ?_
      intro t e ns mem
      have pass := List.all_eq_true.mp inside ⟨_,mem⟩ (List.mem_attach ..)
      change (false || shape false (.production .Statement t e ns)) = true at pass
      exact strong ok supply (sub.child mem).position pass
    · exact strongFallback ok supply loc test
  · rename_i eq
    cases eq
    obtain ⟨mark,inside⟩ := Bool.and_eq_true_iff.mp test
    apply While.label ok _ (eq_of_beq mark) (strong ok supply (loc.trans ⟨[0,2,0],rfl⟩) inside)
    exact loc.trans ⟨[0,0],rfl⟩
  · exact strongFallback ok supply loc test
termination_by sizeOf (Node.production .Statement ts ρ xs)
decreasing_by
  all_goals
    subst_vars
    try have h := List.sizeOf_lt_of_mem mem; simp at h
    simp
    omega

end Ecma262.Runtime.ModuleCoverage.For
