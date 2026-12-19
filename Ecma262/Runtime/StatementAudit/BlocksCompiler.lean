module

public import Ecma262.Runtime.StatementAudit.BlocksNames
public import Ecma262.Runtime.StatementAudit.BlocksGrammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Blocks
open Grammar ScriptSyntax LoopAudit SourceCode Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {cfg c : Config} {x y n : Node} {s : Site}
    {path : List Nat} {ps : List ScriptBody} {part : ScriptBody}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}

def legacy (r : Realm) (cfg : Config) := (r.browser || cfg.annexB) && !cfg.strict

theorem validAt (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (inherited : Inherit n s.path s.tree)
    (leaf : s.tree = .production .BlockStatement ts ρ [.production .Block us σ xs]) :
    accepted r opts (config r (base r) n) (.production .Block us σ xs) = .ok () := by
  rw [leaf] at found
  have entry := inherited (scriptIsStrict n) [0]
  rw [leaf] at entry
  have pos : StrictMode.atPath (scriptIsStrict n) n (s.path.reverse ++ [0]) = some (scriptIsStrict n) := by
    rw [entry]
    cases scriptIsStrict n <;> rfl
  have checked := (local_checked ok
    (occurrence_child (i := 0) (y := .production .Block us σ xs) found rfl) pos).1
  simpa [accepted,base,config,Entry.config,Entry.goal,sourceFeatures,show (NT.Script == NT.Module) = false from rfl] using checked

theorem valid (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .BlockStatement)
    (leaf : s.tree = .production .BlockStatement ts ρ [.production .Block us σ xs]) :
    accepted r opts (config r (base r) n) (.production .Block us σ xs) = .ok () :=
  validAt ok req.occurrence req.inheritance leaf

theorem block_valid (checked : accepted r opts cfg (.production .Block us σ xs) = .ok ())
    (script : cfg.moduleGoal = false) :
    Grammar.LegacyFunctions.validBlock (.production .Block us σ xs) (legacy r cfg) = .ok true := by
  have eq : legacy r cfg = (!(cfg.moduleGoal || cfg.strict) && (cfg.annexB || r.browser)) := by
    simp only [legacy,script,Bool.false_or]
    cases r.browser <;> cases cfg.annexB <;> cases cfg.strict <;> rfl
  rw [eq]
  simp only [accepted,validStatementNode,Node.symbol] at checked
  cases h : Grammar.LegacyFunctions.validBlock (.production .Block us σ xs)
      (!(cfg.moduleGoal || cfg.strict) && (cfg.annexB || r.browser)) with
  | error => rw [h] at checked; cases checked
  | ok v => cases v <;> rw [h] at checked <;> first | rfl | cases checked

def result (web : Bool) (ps : List ScriptBody) : ScriptBody :=
  let body := ScriptBody.list ps
  let code := blockCode (blockDecls body) (ps.map ScriptBody.code) web
  {body.nested code with variables := blockVars body}

theorem lower (valid : Grammar.LegacyFunctions.validBlock x web = .ok true)
    (names : Normal x ps) :
    block web ps = .ok (.block (result web ps) (lex ps)) := by
  obtain ⟨sc,scope,l,v⟩ := names
  cases web with
  | true => rw [block_legacy]; rfl
  | false =>
    have lx : lexicallyDeclaredNames x = .ok (lex ps) := by
      unfold lexicallyDeclaredNames; rw [scope]; exact l
    have vx : varDeclaredNames x = .ok (vars ps) := by
      unfold varDeclaredNames; rw [scope]; exact v
    simp only [Grammar.LegacyFunctions.validBlock,lx,vx,Bind.bind,Except.bind] at valid
    split at valid
    · cases valid
    rename_i no
    split at valid
    · rename_i distinct
      have guard : (!decide (lex ps).Nodup || (lex ps).any (vars ps).contains) = false := by
        simp [distinct,no]
      unfold block checkBlock
      unfold lex vars at guard
      simp only [Bool.false_eq_true,ite_false,guard]
      rfl
    · cases valid

theorem enclose (done : compile r opts x (0::path) cfg false = .ok (.block part ns)) :
    compile r opts (.production .BlockStatement ts ρ [x]) path cfg false = .ok (.body part) := by
  have children : pieces r opts .BlockStatement [x] path cfg false = .ok [.block part ns] := by
    unfold compile at done
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.false_and,Bool.and_false,done]
    rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts .BlockStatement [x] path cfg false
    rw [children]
  rfl

private theorem lowerPieces
    (checked : accepted r opts cfg (.production .Block us σ xs) = .ok ())
    (script : cfg.moduleGoal = false) (names : Normal (.production .Block us σ xs) ps)
    (input : pieces r opts .Block xs path cfg false = .ok ls)
    (children : (ls = [.word a,.word b] ∧ ps = []) ∨ ls = [.word a,.items ps,.word b]) :
    compile r opts (.production .Block us σ xs) path cfg false =
      .ok (.block (result (legacy r cfg) ps) (lex ps)) := by
  have valid := block_valid checked script
  have done := lower valid names
  unfold accepted at checked
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [checked]; whnf; arg 2
    change pieces r opts .Block xs path cfg false
    rw [input]
  rcases children with ⟨rfl,rfl⟩|rfl
  · change checkBlockNode (.production .Block us σ xs) (legacy r cfg) (block (legacy r cfg) []) = _
    unfold checkBlockNode
    rw [valid]
    exact done
  · change checkBlockNode (.production .Block us σ xs) (legacy r cfg) (block (legacy r cfg) ps) = _
    unfold checkBlockNode
    rw [valid]
    exact done

theorem empty (checked : accepted r opts cfg (.production .Block us σ [.terminal a,.terminal b]) = .ok ())
    (script : cfg.moduleGoal = false) :
    compile r opts (.production .Block us σ [.terminal a,.terminal b]) path cfg false =
      .ok (.block (result (legacy r cfg) []) (lex [])) := by
  exact lowerPieces checked script Normal.empty
    (a := (Node.terminal a).text) (b := (Node.terminal b).text)
    (ls := [.word (Node.terminal a).text,.word (Node.terminal b).text]) rfl (.inl ⟨rfl,rfl⟩)

theorem body (checked : accepted r opts cfg (.production .Block us σ [.terminal a,x,.terminal b]) = .ok ())
    (script : cfg.moduleGoal = false) (names : Normal (.production .Block us σ [.terminal a,x,.terminal b]) ps)
    (inner : compile r opts x (1::path) cfg false = .ok (.items ps)) :
    compile r opts (.production .Block us σ [.terminal a,x,.terminal b]) path cfg false =
      .ok (.block (result (legacy r cfg) ps) (lex ps)) := by
  have children : pieces r opts .Block [.terminal a,x,.terminal b] path cfg false =
      .ok [.word (Node.terminal a).text,.items ps,.word (Node.terminal b).text] := by
    unfold compile at inner
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.false_and,Bool.and_false,show 0+1 = (1:Nat) from rfl,inner]
    rfl
  exact lowerPieces checked script names children (.inr rfl)

def item (ts : Grammar.Stream) (ρ : Env) (us : Grammar.Stream) (σ : Env) (node : Node) :=
  Node.production .StatementListItem ts ρ [.production .Statement us σ [node]]

theorem outward (names : Normal (.production .Block vs τ xs) ps) :
    Matches (item ts ρ us σ (.production .BlockStatement ws ν [.production .Block vs τ xs]))
      [result web ps] := by
  obtain ⟨sc,eq,_,v⟩ := names
  refine ⟨Scopes.same sc.normal.onlyVars,?_,rfl,?_⟩
  · change (do return Scopes.same (← scopes (.production .Block vs τ xs)).normal.onlyVars :
        Declarations.Result) = _
    rw [eq]; rfl
  · simp only [variables,List.flatMap_cons,List.flatMap_nil,List.append_nil,result]
    exact v

theorem innerNames (names : Normal (.production .Block vs τ xs) ps) :
    Normal (item ts ρ us σ (.production .BlockStatement ws ν [.production .Block vs τ xs]))
      [result web ps] := by
  obtain ⟨sc,eq,_,v⟩ := names
  refine ⟨Scopes.same sc.normal.onlyVars,?_,?_,?_⟩
  · change (do return Scopes.same (← scopes (.production .Block vs τ xs)).normal.onlyVars :
        Declarations.Result) = _
    rw [eq]; rfl
  · have no : ∀ ds : List IR.VarDecl, blockFunctions {code := .empty,variables := blockVars {code := .empty,variables := ds}} = [] := by
      intro ds
      unfold blockFunctions blockVars
      induction ds with
      | nil => rfl
      | cons d ds ih => cases d <;> exact ih
    have clear := no (ScriptBody.list ps).variables
    change namesOf [] = .ok (lex [result web ps])
    unfold lex blockNames
    simp only [ScriptBody.list,blockDecls,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change namesOf [] = .ok ((blockFunctions {code := .empty,variables := blockVars {code := .empty,variables := (ScriptBody.list ps).variables}}).flatMap _)
    rw [clear]
    rfl
  · simp only [vars,ScriptBody.list,blockVars,result,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [List.filter_filter]
    simp only [Bool.and_self]
    exact v

end Ecma262.Runtime.StatementAudit.Blocks
