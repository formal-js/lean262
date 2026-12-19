module

public import Ecma262.Runtime.SourceTranslation.Block

@[expose] public section

namespace Ecma262.Runtime.SourceTranslation
open Grammar ScriptSyntax
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- StatementListItem restricted to statement productions with no
binding or jump targets. Punctuation is supplied by the grammar. -/
inductive Item : Node → Prop where
  | expression (value : Expression e) :
      Item (.production .StatementListItem ts ρ [.production .Statement a b
        [.production .ExpressionStatement us σ [e,.terminal semi]]])
  | empty : Item (.production .StatementListItem ts ρ [.production .Statement a b
        [.production .EmptyStatement us σ [.terminal semi]]])
  | debugger : Item (.production .StatementListItem ts ρ [.production .Statement a b
        [.production .DebuggerStatement us σ [.terminal word,.terminal semi]]])
  | throwing (value : Expression e) :
      Item (.production .StatementListItem ts ρ [.production .Statement a b
        [.production .ThrowStatement us σ [.terminal word,e,.terminal semi]]])
  | block (body : BlockList xs) :
      Item (.production .StatementListItem ts ρ [.production .Statement us σ
        [.production .BlockStatement vs τ [.production .Block ws φ
          (.terminal l :: xs ++ [.terminal r])]]])

inductive Items : Node → Prop where
  | first (item : Item x) : Items (.production .StatementList ts ρ [x])
  | more (prefixItems : Items xs) (item : Item x) : Items (.production .StatementList ts ρ [xs,x])

inductive Script : Node → Prop where
  | empty : Script (.production .Script ts ρ [])
  | body (items : Items xs) : Script (.production .Script ts ρ [.production .ScriptBody us σ [xs]])

variable {n x : Node} {ts : Stream} {ρ : Env} {r : Realm} {opts : Options}

theorem Item.neutral (item : Item n) : Neutral n := by
  cases item
  case block body => exact BlockItem.neutral (.block body)
  all_goals
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    apply Neutral.parent (by decide)
    simp_all [Neutral.terminal,Expression.neutral]

theorem Items.neutral (items : Items n) : Neutral n := by
  induction items with
  | first item => exact .parent (by decide) (by simpa using item.neutral)
  | more _ item ih =>
    apply Neutral.parent (by decide)
    simp [ih,item.neutral]

theorem Script.neutral (script : Script n) : Neutral n := by
  cases script with
  | empty => exact .parent (by decide) (by simp)
  | body items =>
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    exact .parent (by decide) (by simpa using items.neutral)

theorem Item.gives (item : Item n) (r : Realm) (opts : Options) :
    ∃ run, Gives r opts n (.body (simple run)) := by
  cases item with
  | block body =>
    exact Exists.imp (fun _ h => h.2) ((body.ready r opts).block).compiled
  | empty | debugger => exact ⟨_,rfl⟩
  | expression value | throwing value =>
    obtain ⟨expr,compiled⟩ := value.gives r opts
    unfold Gives at *
    simp only [Node.fold,Node.foldChildren,compiled]
    exact ⟨_,rfl⟩

theorem Items.gives (items : Items n) (r : Realm) (opts : Options) :
    ∃ runs : List IR.Stmt, Gives r opts n (.items (runs.map simple)) := by
  induction items with
  | first item =>
    obtain ⟨run,compiled⟩ := item.gives r opts
    refine ⟨[run],?_⟩
    unfold Gives at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,compiled]
    rfl
  | more _ item ih =>
    obtain ⟨runs,head⟩ := ih
    obtain ⟨run,tail⟩ := item.gives r opts
    refine ⟨runs ++ [run],?_⟩
    unfold Gives at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,head,tail,List.map_append]
    rfl

theorem Items.body (items : Items n) (runs : List IR.Stmt)
    (compiled : Gives r opts n (.items (runs.map simple))) :
    Gives r opts (.production .ScriptBody ts ρ [n]) (.body (ScriptBody.list (runs.map simple))) := by
  have safe := items.neutral
  have tag : n.symbol = some .StatementList := by cases items <;> rfl
  have valid (cfg : Config) (call catchVar : Bool) :
      validStatementNode cfg call catchVar (.production .ScriptBody ts ρ [n]) = .ok () := by
    have direct : StatementErrors.direct (.production .ScriptBody ts ρ [n]) .StatementList = some n := by
      simp [StatementErrors.direct,Node.children,tag]
    simp [validStatementNode,Node.symbol,direct,safe.usingFree]
    rfl
  unfold Gives at *
  rw [Node.fold,Node.foldChildren,Node.foldChildren,compiled]
  funext path cfg tail
  unfold compileNode
  rw [valid]
  rfl

def closed (body : ScriptBody) : Prop :=
  body.freeBreak = false ∧ body.freeContinue = false ∧ body.usingDecl = false ∧
  body.lexical = [] ∧ body.variables = []

theorem closed_list (runs : List IR.Stmt) : closed (ScriptBody.list (runs.map simple)) := by
  induction runs with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons x xs ih => exact ih

theorem Script.gives (script : Script n) (r : Realm) (opts : Options) :
    ∃ body, Gives r opts n (.body body) ∧ closed body := by
  cases script with
  | empty => exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | @body xs ts ρ us σ items =>
    obtain ⟨runs,ok⟩ := items.gives r opts
    have compiled := items.body (ts := us) (ρ := σ) runs ok
    refine ⟨_,?_,closed_list runs⟩
    unfold Gives at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,compiled]
    rfl

theorem script_of_gives (r : Realm) (opts : Options) {source : Source} {body : ScriptBody}
    (parse : ASI.RefinedText {annexB := r.browser} .Script [] source n) (form : Script n)
    (compiled : Gives r opts n (.body body)) (done : closed body) :
    translatedScript r opts {annexB := r.browser} n = .ok body := by
  obtain ⟨br,ct,usingDecl,lex,vars⟩ := done
  have safe := form.neutral
  have names : body.namesValid = true := by simp [ScriptBody.namesValid,lex,vars]
  have newTarget := (safe.contains .NewTarget (by decide)).2
  have superCall := (safe.contains .SuperCall (by decide)).2
  have superProp := (safe.contains .SuperProperty (by decide)).2
  unfold Gives at compiled
  simp only [translatedScript,translateBody,parse.ready,compiled,safe.validLabels,
    containsOutsideFunction,newTarget,superCall,superProp,safe.privateValid,withLegacySites,
    Node.containsRec_eq,safe.functionFree,br,ct,usingDecl,names,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,
    Bind.bind,Except.bind]
  rfl

/-- All complete ASI parses of these forms translate successfully,
including parses with inserted punctuation or refined parentheses. -/
theorem script (r : Realm) (opts : Options) {source : Source}
    (parse : ASI.RefinedText {annexB := r.browser} .Script [] source n) (form : Script n) :
    ∃ body, translatedScript r opts {annexB := r.browser} n = .ok body := by
  obtain ⟨body,compiled,done⟩ := form.gives r opts
  exact ⟨body,script_of_gives r opts parse form compiled done⟩

end Ecma262.Runtime.SourceTranslation
