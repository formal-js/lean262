module

public import Ecma262.Runtime.StatementAudit.ForLoops.Grammar
public import Ecma262.Runtime.CallAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar SourceCode ScriptSyntax LoopAudit
open ForOfAudit (Mode Lhs)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Declarations

def isAnnex (xs : List Node) := xs.any fun x => x.symbol == some .Initializer

/-- Only the Annex B initialized form can have a labelled function for
its body. Its function binding does not escape through the loop. -/
def bodyVars (legacy : Bool) (part : ScriptBody) :=
  if legacy then blockVars part else part.variables

/-- Information about *individual child results*. No loop check, jump
condition, assembled piece, or enclosing declaration name list is assumed. -/
inductive Item (r : Realm) (opts : Options) (cfg : Config) (legacy : Bool) :
    Slot → Node → Piece → Prop where
  | word (eq : spelling ts = w) : Item r opts cfg legacy (.word w) (.terminal ts) (.word w)
  | expr : Item r opts cfg legacy (.call .Expression) (.production .Expression t e ns) (.expr z)
  | rhs : Item r opts cfg legacy (.call .AssignmentExpression)
      (.production .AssignmentExpression t e ns) (.expr z)
  | init : Item r opts cfg legacy (.call .Initializer) (.production .Initializer t e ns) (.expr z)
  | body {part : ScriptBody} (names : varDeclaredNames (.production .Statement t e ns) =
        .ok ((bodyVars legacy part).flatMap IR.VarDecl.names)) :
      Item r opts cfg legacy (.call .Statement) (.production .Statement t e ns) (.body part)
  | variables {bs : BindingList}
      (scope : namesOnly (.production .VariableDeclarationList t e ns) vs)
      (names : namesOf vs = .ok ((ScriptSyntax.variables cfg.strict bs).variables.flatMap IR.VarDecl.names)) :
      Item r opts cfg legacy (.call .VariableDeclarationList)
        (.production .VariableDeclarationList t e ns) (.bindings bs)
  | lexical {part : ScriptBody}
      (names : boundNames (.production .LexicalDeclaration t e ns) = .ok (part.lexical.map LexicalName.name)) :
      Item r opts cfg legacy (.call .LexicalDeclaration)
        (.production .LexicalDeclaration t e ns) (.body part)
  | ref {z : Syntax.Expr}
      (target : z.target = CallAudit.targetOf
        (assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets)
          (.production .LeftHandSideExpression t e ns))) :
      Item r opts cfg legacy (.call .LeftHandSideExpression)
        (.production .LeftHandSideExpression t e ns) (.expr z)
  | assign : Item r opts cfg legacy (.call .LeftHandSideExpression)
      (.production .AssignmentPattern t e ns) (.pattern (.assignment pat))
  | varName (names : boundNames (.production .ForBinding t e ns) = .ok [name]) :
      Item r opts cfg legacy (.call .ForBinding) (.production .ForBinding t e ns) (.name name)
  | varPattern {pat : IR.Pattern}
      (names : boundNames (.production .ForBinding t e ns) = .ok pat.names) :
      Item r opts cfg legacy (.call .ForBinding) (.production .ForBinding t e ns) (.pattern (.binding pat))
  | decl {target : IR.ForTarget}
      (names : boundNames (.production .ForDeclaration t e ns) = .ok target.names) :
      Item r opts cfg legacy (.call .ForDeclaration)
        (.production .ForDeclaration t e ns) (.forDecl target)
  | id (names : boundNames (.production .BindingIdentifier t e ns) = .ok [name]) :
      Item r opts cfg legacy (.call .BindingIdentifier)
        (.production .BindingIdentifier t e ns) (.name name)

inductive Items (r : Realm) (opts : Options) (cfg : Config) (legacy : Bool) :
    List Slot → List Node → List Piece → Prop where
  | nil : Items r opts cfg legacy [] [] []
  | cons (head : Item r opts cfg legacy kind x p) (tail : Items r opts cfg legacy ss xs ps) :
      Items r opts cfg legacy (kind :: ss) (x :: xs) (p :: ps)

variable {r : Realm} {opts : Options} {c cfg : Config} {ts us : Grammar.Stream}
  {ρ σ : Env} {xs ys : List Node} {k nt : NT} {x y n : Node} {s : Site}
  {path : List Nat} {ps : List Piece} {p : Piece} {ss : List Slot} {legacy : Bool}


def Each (r : Realm) (opts : Options) (cfg : Config) (legacy : Bool)
    (xs : List Node) (path : List Nat) (offset : Nat) : Prop :=
  ∀ i nt t e ns, xs[i]? = some (.production nt t e ns) →
    ∃ p, compile r opts (.production nt t e ns) ((offset+i)::path) cfg false = .ok p ∧
      Item r opts cfg legacy (ForOfAudit.role (.call nt)) (.production nt t e ns) p

def Ready (r : Realm) (opts : Options) (n _y : Node) (s : Site) (_k : NT) :=
  Each r opts (config r (base r) n) (isAnnex s.tree.children) s.tree.children s.path 0

private def compileFrom (r : Realm) (opts : Options) (cfg : Config)
    (path : List Nat) (offset : Nat) (xs : List Node) : Syntax.Translation (List Piece) :=
  ((Node.foldChildren (compileNode r opts) xs).zipIdx offset).mapM fun (f,i) =>
    f (i::path) cfg false

private theorem translate {xs : List Node}
    (shape : xs.map position = ss.map some) (ready : Each r opts cfg legacy xs path offset) :
    ∃ ps, compileFrom r opts cfg path offset xs = .ok ps ∧ Items r opts cfg legacy ss xs ps := by
  induction xs generalizing ss offset with
  | nil => cases ss <;> first | exact ⟨[],rfl,.nil⟩ | contradiction
  | cons a xs ih =>
    cases ss with
    | nil => contradiction
    | cons goal ss =>
      obtain ⟨front,back⟩ := List.cons.inj shape
      have more : Each r opts cfg legacy xs path (offset+1) := by
        intro i nt t e ns h
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using ready (i+1) nt t e ns h
      obtain ⟨ps,values,items⟩ := ih back more
      have result : ∃ p, compile r opts a (offset::path) cfg false = .ok p ∧
          Item r opts cfg legacy goal a p := by
        cases a with
        | terminal span =>
          cases Option.some.inj front
          exact ⟨_,rfl,.word rfl⟩
        | token => contradiction
        | production nt t e ns =>
          cases Option.some.inj front
          exact ready 0 nt t e ns rfl
      obtain ⟨p,one,check⟩ := result
      refine ⟨p :: ps,?_,.cons check items⟩
      unfold compileFrom at values ⊢
      unfold compile at one
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,one,values]
      rfl

theorem compiled (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (shape : xs.map position = ss.map some)
    (ready : Each r opts cfg legacy xs path 0) :
    ∃ ps, pieces r opts k xs path cfg false = .ok ps ∧ Items r opts cfg legacy ss xs ps := by
  obtain ⟨ps,h,q⟩ := translate shape ready
  refine ⟨ps,?_,q⟩
  have ne : (k == .IfStatement) = false := by rcases kind with rfl|rfl <;> rfl
  simp only [pieces,Bool.false_and,Bool.and_false,ne,Bool.false_eq_true,ite_false,bind_pure]
  exact h

end Ecma262.Runtime.StatementAudit.ForLoops
