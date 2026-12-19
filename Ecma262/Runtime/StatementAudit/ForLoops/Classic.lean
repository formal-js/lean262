module

public import Ecma262.Runtime.StatementAudit.ForLoops.Assemble

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar SourceCode ScriptSyntax LoopAudit
open ForOfAudit (Mode Lhs)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {c cfg : Config} {ts us : Grammar.Stream}
  {ρ σ : Env} {xs ys : List Node} {k nt : NT} {x y n : Node} {s : Site}
  {path : List Nat} {ps : List Piece} {p : Piece} {ss : List Slot} {legacy : Bool}

open Declarations

inductive Optional : List Node → Option Syntax.Expr → Prop
  | absent : Optional [] none
  | present : Optional [.production .Expression t env ns] (some z)

theorem opt (h : Items r opts cfg false (optionalExpr flag ++ ss) xs ps) :
    ∃ os e ys qs, xs = os ++ ys ∧ ps = e.toList.map Piece.expr ++ qs ∧
      Optional os e ∧ Items r opts cfg false ss ys qs := by
  cases flag
  · exact ⟨[],none,_,_,rfl,rfl,.absent,h⟩
  · obtain ⟨_,_,_,_,_,_,rfl,rfl,more⟩ := Items.expr h
    exact ⟨_,_,_,_,rfl,rfl,.present,more⟩

inductive Start (r : Realm) (cfg : Config) : List Node → Initial → List Node → Prop where
  | expr (h : Optional os z) : Start r cfg (os ++ [.terminal semi]) (.expression z) []
  | vars (sc : namesOnly (.production .VariableDeclarationList t e ns) vs)
      (eq : namesOf vs = .ok ((ScriptSyntax.variables cfg.strict bs).variables.flatMap IR.VarDecl.names)) :
      Start r cfg [.terminal v,.production .VariableDeclarationList t e ns,.terminal semi]
        (.variables bs) vs
  | lex {part : ScriptBody}
      (eq : boundNames (.production .LexicalDeclaration t e ns) = .ok (part.lexical.map LexicalName.name)) :
      Start r cfg [.production .LexicalDeclaration t e ns] (.lexical part) []

theorem start {head : Header} (h : Items r opts cfg false (head.slots ++ ss) xs ps) :
    ∃ first init vs ys qs, xs = first ++ ys ∧ ps = init.parts ++ qs ∧
      Start r cfg first init vs ∧ Items r opts cfg false ss ys qs := by
  cases head with
  | expression flag =>
    rw [Header.slots,List.append_assoc] at h
    obtain ⟨_,_,_,_,rfl,rfl,a,b⟩ := opt h
    obtain ⟨_,_,_,rfl,rfl,_,tail⟩ := Items.word b
    exact ⟨_,_,_,_,_,by rw [List.append_assoc,List.singleton_append],
      by rw [Initial.parts,List.append_assoc,List.singleton_append],.expr a,tail⟩
  | variables =>
    obtain ⟨_,_,_,rfl,rfl,_,more⟩ := Items.word h
    cases more with
    | cons item z =>
      cases item with
      | variables sc eq =>
        obtain ⟨_,_,_,rfl,rfl,_,tail⟩ := Items.word z
        exact ⟨_,_,_,_,_,rfl,rfl,.vars sc eq,tail⟩
  | lexical =>
    cases h with
    | cons item tail =>
      cases item with
      | lexical eq => exact ⟨_,_,_,_,_,rfl,rfl,.lex eq,tail⟩

def Content (first test inc : List Node) (semi rp : Stream) (stmt : Node) :=
  first ++ test ++ [.terminal semi] ++ inc ++ [.terminal rp,stmt]

theorem classicParts {head : Header} {check update : Bool} (all : Items r opts cfg false (forSlots head check update) xs ps) :
    ∃ f lp first init vs test a inc b semi rp t e ns part,
      xs = .terminal f :: .terminal lp ::
        Content first test inc semi rp (.production .Statement t e ns) ∧
      ps = forParts init a b part ∧ Start r cfg first init vs ∧ Optional test a ∧ Optional inc b ∧
      varDeclaredNames (.production .Statement t e ns) = .ok (part.variables.flatMap IR.VarDecl.names) := by
  obtain ⟨f,_,_,rfl,rfl,_,lp⟩ := Items.word all
  obtain ⟨l,_,_,rfl,rfl,_,start'⟩ := Items.word lp
  obtain ⟨_,_,_,_,_,rfl,rfl,head',tail⟩ := start start'
  simp only [tailSlots,List.append_assoc] at tail
  obtain ⟨_,_,_,_,rfl,rfl,x,z⟩ := opt tail
  obtain ⟨semi,_,_,rfl,rfl,_,after⟩ := Items.word z
  obtain ⟨_,_,_,_,rfl,rfl,y,last⟩ := opt after
  obtain ⟨rp,_,_,rfl,rfl,_,stmt⟩ := Items.word last
  obtain ⟨_,_,_,_,rfl,rfl,body⟩ := stmt.body
  refine ⟨f,l,_,_,_,_,_,_,_,semi,rp,_,_,_,_,?_,?_,head',x,y,body⟩
  · simp [Content]
  · simp [forParts]

variable {first test inc : List Node} {init : Initial} {a b : Option Syntax.Expr}
  {f lp semi rp : Grammar.Stream} {part : ScriptBody} {vs : List Node}

def classicTree (ts : Stream) (ρ : Env) (f lp : Stream) (first test inc : List Node)
    (semi rp : Stream) (stmt : Node) :=
  Node.production .ForStatement ts ρ (.terminal f :: .terminal lp ::
    Content first test inc semi rp stmt)

theorem Start.names (h : Start r cfg first init vs) :
    namesOf vs = .ok ((init.vars cfg).flatMap IR.VarDecl.names) := by
  cases h with
  | expr | lex => rfl
  | vars _ names => exact names

theorem scope (h : Start r cfg first init vs) (x : Optional test a) (y : Optional inc b)
    (sc : scopes (.production .Statement us σ xs) = .ok st) :
    namesOnly (classicTree ts ρ f lp first test inc semi rp (.production .Statement us σ xs))
      (vs ++ st.normal.variables) := by
  unfold namesOnly
  cases h with
  | expr p =>
    cases p <;> cases x <;> cases y
    all_goals
      change (do return Scopes.same {variables := (← scopes _).normal.variables} : Declarations.Result) = _
      rw [sc];rfl
  | lex _ =>
    cases x <;> cases y
    all_goals
      change (do return Scopes.same {variables := (← scopes _).normal.variables} : Declarations.Result) = _
      rw [sc];rfl
  | vars names _ =>
    unfold namesOnly at names
    cases x <;> cases y
    all_goals
      change (do return (← scopes _).append (← (do
        return Scopes.same {variables := (← scopes _).normal.variables})) : Declarations.Result) = _
      rw [names,sc];rfl

theorem conflict (h : Start r cfg first init vs) (x : Optional test a) (y : Optional inc b)
    (body : varDeclaredNames (.production .Statement us σ xs) = .ok (part.variables.flatMap IR.VarDecl.names))
    (verified : Checked r opts cfg
      (classicTree ts ρ f lp first test inc semi rp (.production .Statement us σ xs))) :
    init.conflict part = false := by
  cases h with
  | expr | vars => rfl
  | lex names =>
    cases x <;> cases y <;> exact verified.lexical rfl rfl rfl names body

theorem supportClassic (origin : Origin c (.production .ForStatement ts ρ xs))
    (checked : Checked r opts cfg (.production .ForStatement ts ρ xs))
    (ready : Each r opts cfg (isAnnex xs) xs path 0) :
    Supported r opts cfg (.production .ForStatement ts ρ xs) path := by
  obtain ⟨head,test,inc,shape⟩ := classicShape origin
  have no : isAnnex xs = false := by
    rw [annex shape]
    rcases head with (_|_)|_|_ <;> cases test <;> cases inc <;> rfl
  rw [no] at ready
  obtain ⟨_,pieces,items⟩ := compiled (.inl rfl) shape ready
  obtain ⟨f,l,_,init,vs,_,a,_,b,semi,rp,_,_,_,part,rfl,rfl,h,x,y,body⟩ := classicParts items
  obtain ⟨sc,done,names⟩ := fromBody body
  have clean := conflict h x y body checked
  refine ⟨classic cfg init a b part,?_,⟨_,scope h x y done,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [compile_for checked.valid pieces,clean];rfl
  · change namesOf _ = .ok (((init.vars cfg) ++ part.variables).flatMap IR.VarDecl.names)
    rw [List.flatMap_append]
    exact names_append h.names names

end Ecma262.Runtime.StatementAudit.ForLoops
