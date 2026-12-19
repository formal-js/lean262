module

public import Ecma262.Runtime.IfAudit.Branch
public import Ecma262.Runtime.LoopAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IfAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
    {ts : Stream} {ρ : Env} {f : Phrase} {test : Syntax.Expr} {yes : ScriptBody}
    {no : Option ScriptBody} {parts : List Piece}

def armTail (a : Arm) (tail : Bool) : Bool :=
  match a.kind with
  | .statement => tail
  | .declaration => false

def armAt (r : Realm) (opts : Options) (cfg : Config) (tail : Bool) (path : List Nat)
    (a : Arm) (s : ScriptBody) :=
  compile r opts a.node path cfg (armTail a tail) = .ok (.body s)

def compiledElse (r : Realm) (opts : Options) (cfg : Config) (tail : Bool) (path : List Nat) :
    Option (Token × Arm) → Option ScriptBody → Prop
  | none, none => True
  | some (_,a), some s => armAt r opts cfg tail (6::path) a s
  | _,_ => False

/-- The trailing arm, when present, is translated even if evaluation of
the test would make it unreachable. -/
structure Children (r : Realm) (opts : Options) (cfg : Config) (tail : Bool)
    (path : List Nat) (f : Phrase) (test : Syntax.Expr) (yes : ScriptBody)
    (no : Option ScriptBody) : Prop where
  testInput : compile r opts f.test (2::path) cfg false = .ok (.expr test)
  first : armAt r opts cfg tail (4::path) f.yes yes
  last : compiledElse r opts cfg tail path f.no no

def alternative (f : Phrase) (no : Option ScriptBody) : Option ScriptBody :=
  f.no.bind fun (_,a) => no.map a.body

def assemble (test : Syntax.Expr) (yes : ScriptBody) : Option ScriptBody → ScriptBody
  | none => yes.nested (.ifThen test.code yes.code)
  | some alt => (ScriptBody.list [yes,alt]).nested (.ifElse test.code yes.code alt.code)

def armPieces (f : Phrase) (test : Syntax.Expr) (yes : ScriptBody)
    (no : Option ScriptBody) : List Piece :=
  [.word wordIf,.word [40],.expr test,.word [41],.body (f.yes.body yes)] ++
    match alternative f no with
    | none => []
    | some alt => [.word wordElse,.body alt]

private theorem branch_result {a : Arm} {s : ScriptBody} {i : Nat}
    (legal : a.legal cfg = true) (child : armAt r opts cfg tail (i::path) a s) :
    (do
      let part ← Node.fold (compileNode r opts) a.node (i::path) cfg
        (a.node.symbol == some NT.Statement && tail)
      if NT.IfStatement == NT.IfStatement then ifArm cfg (some a.node) part else pure part) =
      .ok (.body (a.body s)) := by
  have eq : (a.node.symbol == some NT.Statement && tail) = armTail a tail := by
    rcases a with ⟨(_|_),_,_,_⟩ <;> cases tail <;> rfl
  unfold armAt compile at child
  rw [eq,child]
  exact arm legal

private theorem inputs (admitted : Admitted source base rest f) (ok : f.legal cfg = true)
    (children : Children r opts cfg tail path f test yes no) :
    pieces r opts .IfStatement f.nodes path cfg tail = .ok (armPieces f test yes no) := by
  obtain ⟨cond,first,last⟩ := children
  have tokenText (t : Token) : spelling [t] = t.text.map Fin.val := by simp [spelling]
  obtain ⟨kw,lp,rp,_,_,endShape⟩ := admitted
  obtain ⟨fy,fn⟩ := Bool.and_eq_true_iff.mp ok
  unfold compile at cond
  have atYes := branch_result fy first
  cases shape : f.no with
  | none =>
    rw [shape] at last
    cases no with
    | some _ => contradiction
    | none =>
      cases tail <;>
        simp only [pieces,Phrase.nodes,shape,List.cons_append,List.nil_append,Node.foldChildren,
          List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil] <;>
        erw [cond,atYes] <;>
        simp only [armPieces,alternative,shape,← kw,← lp,← rp,← tokenText] <;> rfl
  | some pair =>
    obtain ⟨token,a⟩ := pair
    rw [shape] at last endShape fn
    cases no with
    | none => contradiction
    | some s =>
      change armAt r opts cfg tail (6::path) a s at last
      have atNo := branch_result (a := a) fn last
      have otherwise : token.text.map Fin.val = wordElse := endShape.1
      cases tail <;>
        simp only [pieces,Phrase.nodes,shape,List.cons_append,List.nil_append,Node.foldChildren,
          List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil] <;>
        erw [cond,atYes,atNo] <;>
        simp only [armPieces,alternative,shape,← kw,← lp,← rp,← otherwise,← tokenText] <;> rfl

theorem rejected (bad : f.legal {cfg with annexB := cfg.annexB || r.browser} = false) :
    compile r opts (.production .IfStatement ts ρ f.nodes) path cfg tail = .error .syntaxError := by
  have invalid := local_check (r := r) (cfg := cfg) (f := f) (opts := opts) (ts := ts) (ρ := ρ)
  rw [bad] at invalid
  unfold localCheck at invalid
  conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [invalid]
  rfl

theorem compiled (admitted : Admitted source base rest f) (ok : f.legal cfg = true)
    (children : Children r opts cfg tail path f test yes no) :
    compile r opts (.production .IfStatement ts ρ f.nodes) path cfg tail =
      .ok (.body (assemble test (f.yes.body yes) (alternative f no))) := by
  have parts := inputs admitted ok children
  have valid := local_check (r := r) (cfg := cfg) (f := f) (opts := opts) (ts := ts) (ρ := ρ)
  rw [legal_browser ok] at valid
  unfold localCheck at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts .IfStatement f.nodes path cfg tail
    rw [parts]
  unfold armPieces
  cases alternative f no <;> rfl

end Ecma262.Runtime.IfAudit
