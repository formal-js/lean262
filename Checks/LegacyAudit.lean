import Ecma262.Runtime.LegacyAudit
import Ecma262.Runtime.IdentifierReference.Long
import Checks.LegacyFunctions

namespace Checks.LegacyAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar Grammar.SourceCode
open Grammar.JSONScript (Build)
open Checks.Declarations (lp rp lb rb fn)

set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

/-- The existing generated ordinary block remains a candidate. -/
theorem real_block :
    let node := root LegacyFunctions.parsed
    Grammar.LegacyFunctions.candidates node = .ok [⟨LegacyFunctions.path,Declarations.y⟩] ∧
    Runtime.LegacyFunctions.forCode node true [8,4] =
       .ok [⟨LegacyFunctions.path ++ [8,4],Declarations.y⟩] :=
  ⟨rfl,rfl⟩

def cfg : Config := {annexB := true}
def ifTok : Token := ⟨[105,102],false,[]⟩
def falsity : Token := ⟨[102,97,108,115,101],false,[]⟩
def spaced (t : Token) : Token := ⟨t.text,false,[32]⟩
def decl (t : Token) := [fn,spaced t,lp,rp,lb,rb]
def tokens (t : Token) := [ifTok,lp,falsity,rp] ++ decl t

def condition : Build cfg .Expression [falsity] :=
  Build.expression (Build.assignment (Build.literal
    (Build.token falsity (.tail _ (.head _)) (Derivation.call
      (part := input falsity.text) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.chars rfl .done) rfl .done))))

variable {t : Token}

/-- if(false) function <name>(){} in a non-strict Annex B Script. -/
def program (p : Parse cfg .IdentifierName [] (input t.text)) (wide : 10 < t.text.length) :
    Parse cfg .Script [] (tokens t) := by
  refine Derivation.call (part := tokens t) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 3
    refine Derivation.call (part := tokens t) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens t) (ts := []) (r := ⟨[],_,.always⟩)
    (by iterate 4 apply List.Mem.tail
        exact .head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens t) (ts := []) (r := ⟨[],_,.always⟩)
    (by iterate 5 apply List.Mem.tail
        exact .head _) (by simp) (.word (t := ifTok) rfl (.word (t := lp) rfl
      (condition.call (tail := rp :: decl t) (.word (t := rp) rfl ?_)))) rfl .done
  refine Derivation.call (part := decl t) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := fn) rfl ?_) rfl (.look rfl .done)
  refine Derivation.call (part := [spaced t]) (ts := [lp,rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := lp) rfl ?_)
  · refine Derivation.call (part := [spaced t]) (ts := [lp,rp,lb,rb])
      (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp)
      (.token (t := spaced t) (Build.lexical p _) .done) ?_ .done
    have ok := (IdentifierReference.not_reserved (t.text.map Fin.val) (by simpa)).1
    simp [Condition.holds,spelling,spaced,ok]
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
  exact Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def env : Env := fun _ => false
def pass (ρ : Env) := bindArgs cfg ρ [.pass .Yield,.pass .Await,.pass .Return]
def listEnv := bindArgs cfg env [.off .Yield,.off .Await,.off .Return]
def inside := pass (pass (pass listEnv))
def fnEnv := bindArgs cfg inside [.pass .Yield,.pass .Await,.off .Default]
def argEnv := bindArgs cfg fnEnv [.off .Yield,.off .Await]
def body := Node.production .FunctionBody [] argEnv [
  .production .FunctionStatementList [] (bindArgs cfg argEnv [.pass .Yield,.pass .Await]) []]

def binding (t : Token) (ns : List Node) := Node.production .BindingIdentifier [spaced t]
  (bindArgs cfg fnEnv [.pass .Yield,.pass .Await])
  [.production .Identifier [spaced t] env [.token .IdentifierName (spaced t) ns]]

def routine (t : Token) (ns : List Node) := Node.production .FunctionDeclaration (decl t) fnEnv [
  .terminal [fn],binding t ns,.terminal [lp],.production .FormalParameters [] argEnv [],
  .terminal [rp],.terminal [lb],body,.terminal [rb]]

def branch (t : Token) (ns : List Node) := Node.production .IfStatement (tokens t) inside [
  .terminal [ifTok],.terminal [lp],condition.node (bindArgs cfg inside [.on .In,.pass .Yield,.pass .Await])
    (rp :: decl t),.terminal [rp],routine t ns]

def tree (t : Token) (ns : List Node) := Node.production .Script (tokens t) env [
  .production .ScriptBody (tokens t) env [
    .production .StatementList (tokens t) listEnv [
      .production .StatementListItem (tokens t) (pass listEnv) [
        .production .Statement (tokens t) (pass (pass listEnv)) [branch t ns]]]]]

theorem root_eq (p : Parse cfg .IdentifierName [] (input t.text)) (wide : 10 < t.text.length) :
    root (program p wide) = tree t [root p] := by
  change tree t (Build.lexical p env).forest = _
  rw [Build.lexical_forest]

private theorem ordinary (p : Parse cfg .IdentifierName [] ts) :
    ∃ ρ first tail, root p = .production .IdentifierName ts ρ (first::tail) := by
  cases p with
  | call r _ sub _ endD =>
    cases endD
    change _ ∈ rulesIdentifierName at r
    simp only [rulesIdentifierName,List.mem_cons,List.not_mem_nil,or_false] at r
    have nonempty : ∃ first tail, sub.forest = first :: tail := by
      generalize _ ++ [] = input at sub
      rcases r with rfl|rfl <;> cases sub <;> exact ⟨_,_,rfl⟩
    obtain ⟨first,tail,eq⟩ := nonempty
    exact ⟨_,first,tail,congrArg (Node.production .IdentifierName _ _) eq⟩

theorem limit (p : Parse cfg .IdentifierName [] (input t.text)) (wide : 10 < t.text.length)
    (read : identifierCodePoints (.token .IdentifierName t [root p]) = some t.text)
    (large : 2^53 ≤ (t.text.flatMap UTF16.encode).length) :
    boundNames (routine t [root p]) = .error .stringLimit := by
  obtain ⟨ρ,first,tail,h⟩ := ordinary p
  rw [h] at read ⊢
  let token := Node.token .IdentifierName (spaced t) [.production .IdentifierName (input t.text) ρ (first::tail)]
  have decode : identifierCodePoints token = some t.text := read
  have none : fromUnits (t.text.flatMap UTF16.encode) = none := dite_eq_right (Nat.not_lt.mpr large)
  have present : t.text.isEmpty = false := by
    have ne : t.text ≠ [] := fun h => by rw [h] at wide; contradiction
    simp [ne]
  change (do return [← ModuleNames.identifier token] : ModuleResult (List JSString)) = _
  have missing : ModuleNames.identifier token = .error .stringLimit := by
    unfold token at *
    simp only [ModuleNames.identifier,decode,none,present,Bool.false_eq_true,ite_false]
    rfl
  rw [missing]
  rfl

theorem complete (ok : fullyRefined name = true) (t : Token) :
    fullyRefined (tree t [name]) = true := by
  let one := fun x : Bool => true && (x && true)
  have bound : fullyRefined (binding t [name]) = true := by
    change one (one (one (fullyRefined name))) = true
    rw [ok]
    rfl
  have routineOk : fullyRefined (routine t [name]) = true := by
    change one (fullyRefined (binding t [name])) = true
    rw [bound]
    rfl
  change one (one (one (one (one (one (fullyRefined (routine t [name]))))))) = true
  rw [routineOk]
  rfl

theorem synthetic (fail : boundNames (routine t ns) = .error .stringLimit) :
    StatementErrors.syntheticBlocks (branch t ns) = .error .stringLimit := by
  unfold StatementErrors.syntheticBlocks
  have list : (branch t ns).children = [Node.terminal [ifTok],.terminal [lp],condition.node
      (bindArgs cfg inside [.on .In,.pass .Yield,.pass .Await]) (rp :: decl t),.terminal [rp],
      routine t ns] := rfl
  rw [list]
  simp only [List.forIn_cons,fail]
  rfl

private def test (strict : Bool) (node : Node) : ModuleResult Unit := do
  let localCfg := {cfg with strict}
  validStatementNode localCfg false false node
  match node.symbol with
  | some .IfStatement => StatementErrors.syntheticBlocks node
  | some .ScriptBody | some .ModuleBody | some .FunctionBody | some .ClassStaticBlockBody =>
    unless validLabelsFor localCfg node do
      if StatementErrors.oversizedLabel node then throw .stringLimit
      else throw .syntaxError
  | _ => pure ()

private def visit (node : Node) (below : List (Bool → Bool → ModuleResult Unit))
    (outer pending : Bool) : ModuleResult Unit := do
  let strict := StrictMode.mode outer node
  test strict node
  for (child,walk) in node.children.zip below do
    walk (strict || StrictMode.childStrict pending node child)
      (if strict then false else StrictMode.pendingArrow node child)

theorem rejected (ready : fullyRefined (tree t ns) = true)
    (fail : boundNames (routine t ns) = .error .stringLimit) :
    validStatements cfg false false (tree t ns) = .error .stringLimit := by
  unfold validStatements
  simp only [Supplemental.normalize_complete ready,ready,ite_true]
  have bad : (branch t ns).fold visit false false = .error .stringLimit := by
    have failed : test (StrictMode.mode false (branch t ns)) (branch t ns) = .error .stringLimit :=
      synthetic fail
    have step : (branch t ns).fold visit =
        visit (branch t ns) (Node.foldChildren visit (branch t ns).children) := rfl
    rw [step,visit]
    simp only [failed]
    rfl
  let one := fun x : ModuleResult Unit => (do for _ in [()] do x : ModuleResult Unit)
  change one (one (one (one (one ((branch t ns).fold visit false false))))) = _
  rw [bad]
  rfl

open Grammar.LegacyFunctions (walk Site Scope)

theorem detected (fail : boundNames (routine t ns) = .error .stringLimit) :
    Runtime.LegacyFunctions.forCode (tree t ns) true [] true = .error .stringLimit := by
  let path := [0,0,0,0,0]
  let scope : Scope := ⟨[],none⟩
  have bad : (branch t ns).fold (walk true) path scope = .error .stringLimit := by
    have step : (branch t ns).fold (walk true) = walk true (branch t ns)
        (Node.foldChildren (walk true) (branch t ns).children) := rfl
    rw [step]
    have unfolded := fail
    unfold branch
    rw [walk]
    simp only [Node.children,Node.foldChildren,List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons,
      unfolded]
    rfl
  have missing : Grammar.LegacyFunctions.candidates (tree t ns) [] true = .error .stringLimit := by
    let one := fun x : ModuleResult (List Site) => (do
      let lists ← [x].mapM id
      return lists.flatten : ModuleResult (List Site))
    change one (one (one (one (one ((branch t ns).fold (walk true) path scope))))) = _
    rw [bad]
    rfl
  unfold Runtime.LegacyFunctions.forCode
  rw [missing]
  rfl

/-- All widths beyond the String domain. The unselected arm binds a
grammatically valid name. Top-level scope extraction sees no declarations,
while the required synthetic block fails before candidate processing. -/
theorem oversized (size : Nat) (large : 2^53 ≤ size) :
    ∃ (t : Token) (d : Parse cfg .Script [] (tokens t)),
      (t.text.flatMap UTF16.encode).length = size ∧
      fullyRefined (root d) = true ∧
      lexicallyDeclaredNames (root d) = .ok [] ∧ varDeclaredNames (root d) = .ok [] ∧
      validStatements cfg false false (root d) = .error .stringLimit ∧
      Runtime.LegacyFunctions.forCode (root d) true [] true = .error .stringLimit := by
  obtain ⟨t,p,width,decode,ok⟩ := LiteralObjects.IdentifierParse.lexical cfg (size-1)
  have length : (t.text.flatMap UTF16.encode).length = size := by omega
  have wide : 10 < t.text.length := by
    have bounds := LiteralBounds.width_bounds t.text
    rw [← LiteralBounds.width_eq] at bounds
    omega
  have big := limit p wide decode (by omega)
  refine ⟨t,program p wide,length,?_⟩
  rw [root_eq]
  exact ⟨complete ok t,rfl,rfl,rejected (complete ok t) big,detected big⟩

end Checks.LegacyAudit
