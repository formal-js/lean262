module

public import Ecma262.Runtime.ExpressionCoverage.Binary.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Binary
open Grammar ScriptSyntax LoopAudit StatementAudit
open StatementAudit.Bindings (Retained Row)
open SyntaxCoverage (binaryLevels dispatch)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
  {path : List Nat} {tail : Bool} {parts : List Piece} {v : List Nat}
  {x y z : Node} {a b d : Piece}

def PieceAt (ctx : Context) (k : NT) (xs : List Node) (path : List Nat) (tail : Bool)
    (i : Nat) (x : Node) (p : Piece) :=
  compile ctx.realm ctx.opts x (i::path) ctx.cfg (Tail.child k xs i && tail) = .ok p

theorem one (m : k ∈ binaryLevels) (p : PieceAt ctx k [x] path tail 0 x a) :
    pieces ctx.realm ctx.opts k [x] path ctx.cfg tail = .ok [a] := by
  have ne : (k == NT.IfStatement) = false := by
    rw [beq_eq_false_iff_ne];rintro rfl;contradiction
  unfold PieceAt compile at p
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
    List.mapM_nil,p,ne,Bool.false_eq_true,ite_false]
  rfl

theorem three (m : k ∈ binaryLevels)
    (p : PieceAt ctx k [x,y,z] path tail 0 x a) (q : PieceAt ctx k [x,y,z] path tail 1 y b)
    (w : PieceAt ctx k [x,y,z] path tail 2 z d) :
    pieces ctx.realm ctx.opts k [x,y,z] path ctx.cfg tail = .ok [a,b,d] := by
  have ne : (k == NT.IfStatement) = false := by
    rw [beq_eq_false_iff_ne];rintro rfl;contradiction
  unfold PieceAt compile at p q w
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
    List.mapM_nil,Nat.reduceAdd,p,q,w,ne,Bool.false_eq_true,ite_false]
  rfl

theorem five {us vs : Grammar.Stream} (m : k ∈ binaryLevels)
    (p : PieceAt ctx k [x,.terminal us,y,.terminal vs,z] path tail 0 x a)
    (q : PieceAt ctx k [x,.terminal us,y,.terminal vs,z] path tail 2 y b)
    (w : PieceAt ctx k [x,.terminal us,y,.terminal vs,z] path tail 4 z d) :
    pieces ctx.realm ctx.opts k [x,.terminal us,y,.terminal vs,z] path ctx.cfg tail =
      .ok [a,.word (spelling us),b,.word (spelling vs),d] := by
  have ne : (k == NT.IfStatement) = false := by
    rw [beq_eq_false_iff_ne];rintro rfl;contradiction
  unfold PieceAt compile at p q w
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
    List.mapM_nil,Nat.reduceAdd,p,q,w,ne,Bool.false_eq_true,ite_false]
  rfl

theorem private_piece (v : Valid ctx (.token .PrivateIdentifier tok sub)) :
    ∃ name, PieceAt ctx k xs path tail 0 (.token .PrivateIdentifier tok sub)
      (.part (.name name true)) := by
  let node := Node.token .PrivateIdentifier tok sub
  have h := v.here.2
  change (do
    let some ps := identifierCodePoints node | throw .syntaxError
    unless (fromUnits (ps.flatMap UTF16.encode)).isSome do throw .stringLimit :
      ModuleResult Unit) = .ok () at h
  cases decoded : identifierCodePoints node with
  | none => rw [decoded] at h; contradiction
  | some ps =>
    rw [decoded] at h
    cases string : fromUnits (ps.flatMap UTF16.encode) with
    | none => simp [string] at h
    | some name =>
      refine ⟨name,?_⟩
      change (do return ofPart (← Syntax.token ctx.realm ctx.cfg .PrivateIdentifier node)
          : Syntax.Translation Piece) = _
      simp only [Syntax.token,decoded,string]
      rfl

private theorem mult_row (p : Retained c .MultiplicativeOperator x) :
    ∃ us env span, x = .production .MultiplicativeOperator us env [.terminal span] ∧
      (spelling span = [42] ∨ spelling span = [47] ∨ spelling span = [37]) := by
  cases p with
  | @make env ts rest raw refined lic step marks =>
    obtain ⟨row,m,h⟩ := SourceAgreement.Localization.Layouts.layout rfl lic
    change row ∈ [[Atom.word [42]],[.word [47]],[.word [37]]] at m
    have kids : ∃ ys, refined = Node.production .MultiplicativeOperator ts env ys ∧
        RefinesChildren c raw ys := by
      cases step with
      | unchanged => exact ⟨_,rfl,StatementAudit.unchanged _⟩
      | production sub => exact ⟨_,rfl,sub⟩
      | assignment _ _ ctx => simp [Supplemental.assignmentContext] at ctx
    obtain ⟨_,rfl,sub⟩ := kids
    rw [LegacyAudit.production]
    have shape := Bindings.project h sub marks
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    all_goals
      generalize LegacyAudit.restored _ _ = xs at shape ⊢
      cases shape with
      | word hw last =>
        cases last
        exact ⟨_,_,_,rfl,by simp [hw]⟩

theorem mult_piece (p : Retained ctx.grammar .MultiplicativeOperator x) :
    ∃ v, infixWord v = true ∧ PieceAt ctx k xs path tail 1 x (.word v) := by
  obtain ⟨us,env,span,rfl,m⟩ := mult_row p
  refine ⟨spelling span,by rcases m with e|e|e <;> rw [e] <;> rfl,?_⟩
  change (do return ofPart (← Syntax.production ctx.realm ctx.cfg ctx.opts.legacyCallTargets
      .MultiplicativeOperator [.word (spelling span)] (Tail.child k xs 1 && tail)) :
      Syntax.Translation Piece) = .ok (.word (spelling span))
  rcases m with e|e|e <;> rw [e] <;> rfl

end Ecma262.Runtime.ExpressionCoverage.Binary
