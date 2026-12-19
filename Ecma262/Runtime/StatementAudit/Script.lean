module

public import Ecma262.Runtime.StatementAudit.Order
public import Ecma262.Runtime.StatementAudit.Evaluation
public import Ecma262.Runtime.SourceTranslation.Modules

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit Syntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c cfg : Config} {r : Realm} {opts : Options} {x : Node}
    {ts us : Grammar.Stream} {ρ σ : Env} {sites : List Site}

def top (xs : Translation (List ScriptBody)) : Translation ScriptBody :=
  xs.map ScriptBody.list

theorem body_compile {xs : Translation (List ScriptBody)}
    (parts : compile r opts x [0,0] cfg false = xs.map Piece.items)
    (legal : StatementErrors.containsUsing x = false)
    (kind : x.symbol = some .StatementList) :
    compile r opts (.production .ScriptBody us σ [x]) [0] cfg false =
      (top xs).map Piece.body := by
  have valid : accepted r opts cfg (.production .ScriptBody us σ [x]) = .ok () := by
    cases x <;> simp [Node.symbol] at kind <;> subst_vars
    all_goals simp [accepted, validStatementNode,Node.symbol,StatementErrors.direct,Node.children,legal]
    all_goals rfl
  have p : pieces r opts .ScriptBody [x] [0] cfg false =
      xs.map (fun items => [Piece.items items]) := by
    unfold compile at parts
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.and_false,parts]
    cases xs <;> rfl
  unfold accepted at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts .ScriptBody [x] [0] cfg false
    rw [p]
  cases xs <;> rfl

theorem script_compile {answer : Translation ScriptBody}
    (child : compile r opts x [0] cfg false = answer.map Piece.body) :
    compile r opts (.production .Script ts ρ [x]) [] cfg false =
      answer.map Piece.body := by
  have p : pieces r opts .Script [x] [] cfg false =
      answer.map (fun body => [Piece.body body]) := by
    unfold compile at child
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.and_false,child]
    cases answer <;> rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts .Script [x] [] cfg false
    rw [p]
  cases answer <;> rfl

def tree (ts us : Grammar.Stream) (ρ σ : Env) (x : Node) :=
  Node.production .Script ts ρ [.production .ScriptBody us σ [x]]

theorem Order.kind (p : Order c x path tail sites) : x.symbol = some .StatementList := by
  cases p <;> rfl

theorem using_rejected (r : Realm) (opts : Options) (cfg : Config)
    (present : StatementErrors.containsUsing x = true) (kind : x.symbol = some .StatementList) :
    compile r opts (.production .ScriptBody us σ [x]) [0] cfg false = .error .syntaxError := by
  have bad : accepted r opts cfg (.production .ScriptBody us σ [x]) = .error .syntaxError := by
    cases x <;> simp [Node.symbol] at kind <;> subst_vars
    all_goals simp [accepted,validStatementNode,Node.symbol,StatementErrors.direct,Node.children,present]
    all_goals rfl
  unfold accepted at bad
  conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [bad]
  rfl

def config (r : Realm) (c : Config) (n : Node) : Config :=
  {c with strict := scriptIsStrict n,annexB := c.annexB || r.browser}

def invalid (n : Node) (s : ScriptBody) : Bool :=
  s.freeBreak || s.freeContinue || s.usingDecl || !s.namesValid ||
  (containsOutsideFunction n .NewTarget || containsOutsideFunction n .SuperCall ||
   containsOutsideFunction n .SuperProperty || !allPrivateIdentifiersValid n [])

def finishScript (r : Realm) (opts : Options) (c : Config) (n : Node)
    (body : Translation ScriptBody) : Translation ScriptBody :=
  let cfg := config r c n
  if validLabelsFor cfg n then do
    let s ← body
    if invalid n s then throw .syntaxError
    withLegacySites cfg opts n [] s
  else .error (labelError n)

theorem finish_eq {answer : Translation ScriptBody} (ready : runtimeCoversReady n = true)
    (script : n.symbol = some .Script)
    (value : compile r opts n [] (config r c n) false = answer.map Piece.body) :
    translatedScript r opts c n = finishScript r opts c n answer := by
  have off : Tail.functionRoot (config r c n).strict n = false := by
    simp [Tail.functionRoot,script]
  unfold translatedScript finishScript
  unfold compile at value
  unfold config at *
  simp only [translateBody,ready,Bool.not_true,Bool.false_eq_true,ite_false,off,value]
  split <;> simp only [Bind.bind,Except.bind,throw]
  all_goals try rfl
  all_goals
    cases answer with
    | error => rfl
    | ok s =>
      simp only [Except.map,invalid]
      split
      · next h => simp only [h,Bool.true_or,ite_true]; rfl
      · next h => simp only [Bool.eq_false_iff.mpr h,Bool.false_or]

def content (x : Node) (sites : List Site) (f : Site → Translation ScriptBody) :
    Translation ScriptBody :=
  if StatementErrors.containsUsing x then .error .syntaxError else top (sites.mapM f)

theorem Order.content_eq (form : Order c x [0,0] false sites)
    (r : Realm) (opts : Options) (cfg : Config) :
    compile r opts (tree ts us ρ σ x) [] cfg false =
      (content x sites (read r opts cfg)).map Piece.body := by
  apply script_compile
  unfold content
  cases present : StatementErrors.containsUsing x with
  | false => exact body_compile (form.value r opts cfg) present form.kind
  | true => exact using_rejected _ _ _ present form.kind

theorem from_text (parse : ASI.RefinedText c .Script [] src n) (r : Realm) (opts : Options) :
    (n.children = [] ∧ translatedScript r opts c n =
      .ok { code := .done (.normal (some .undefined)) }) ∨
    ∃ ts us ρ σ x sites, n = tree ts us ρ σ x ∧ Order c x [0,0] false sites ∧
      translatedScript r opts c n = finishScript r opts c n
        (content x sites (read r opts (config r c n))) := by
  have ready : runtimeCoversReady n = true := by
    rw [runtimeCoversReady_eq,Supplemental.normalize_complete parse.complete,parse.complete]
  cases source parse with
  | empty => left; exact ⟨rfl,rfl⟩
  | body list =>
    obtain ⟨sites,form⟩ := order list [0,0] false
    exact .inr ⟨_,_,_,_,_,sites,rfl,form,
      finish_eq ready rfl (form.content_eq r opts _)⟩

end Ecma262.Runtime.StatementAudit
