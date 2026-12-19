import Ecma262.Runtime.SourceDecision
import Ecma262.Runtime.StatementAudit.Conditional.Nested
import Checks.IfAudit

namespace Checks.ConditionalSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar ScriptSyntax StatementAudit Conditional SourceCode
open Checks.IfAudit (short nested)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {s : Site} {n y : Node}

theorem ordinaryOnly (mode : r.browser = false ∨ scriptIsStrict n = true)
    (test : TestReady r opts n s) (arms : OrdinaryReady r opts n s) :
    Ready r opts n y s .IfStatement := by
  refine ⟨test,arms,?_⟩
  intro i _ ts ρ xs v _ allowed
  rcases mode with h | h <;> simp [Permitted,config,base,h] at allowed

theorem empty (a b : Grammar.Stream) (ρ σ : Env) (t : Grammar.Stream) (path : List Nat) :
    StatementReady r opts cfg
      (.production .Statement a ρ [.production .EmptyStatement b σ [.terminal t]]) path :=
  ⟨plain .empty,rfl,rfl,rfl,rfl⟩

theorem debugger (a b : Grammar.Stream) (ρ σ : Env) (kw t : Grammar.Stream) (path : List Nat) :
    StatementReady r opts cfg
      (.production .Statement a ρ [.production .DebuggerStatement b σ [.terminal kw,.terminal t]]) path :=
  ⟨plain .debugger,rfl,rfl,rfl,rfl⟩

/-- The short form needs no translation hypotheses. Its only actual
statement is empty and the condition is a literal. -/
theorem short_form (leaf : s.tree = root short) : Ready r opts n y s .IfStatement := by
  constructor
  · intro ts ρ xs v
    have child := v.child
    rw [leaf] at child
    cases child
    unfold config base
    cases r.browser <;> cases scriptIsStrict n <;> exact ⟨_,rfl⟩
  · intro i pos ts ρ xs v
    have child := v.child
    rw [leaf] at child
    rcases pos with rfl | rfl <;> cases child
    exact empty _ _ _ _ _ _
  · intro i pos ts ρ xs v
    have child := v.child
    rw [leaf] at child
    rcases pos with rfl | rfl <;> cases child

open Checks.IfAudit (web MatchWeb webTokens elseT falseWeb functionArm)
open Checks.Declarations (lp rp lb rb yieldTok defTokens fn)

/-- Include the space after else in the second function token so that
the two keywords remain separate under the lexical grammar. -/
def otherTokens := [{fn with leading := [32]},yieldTok,lp,rp,lb,rb]

def otherArm : MatchWeb .FunctionDeclaration otherTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := otherTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl next
  refine Derivation.call (part := [yieldTok]) (ts := lp :: rp :: lb :: rb :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word rfl .done) rfl (.word rfl ?_)
  refine Derivation.call (part := []) (ts := rp :: lb :: rb :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  refine Derivation.call (part := []) (ts := rb :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Derivation.call (part := []) (ts := rb :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def pairTokens := webTokens ++ elseT :: otherTokens

/-- The two arms declare the same function name at distinct paths. -/
def parsed : Parse web .Script [] pairTokens := by
  refine Derivation.call (part := pairTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 3 prefixRule pairTokens leaving []
  refine Derivation.call (part := pairTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  refine Derivation.call (part := pairTokens) (ts := []) (r := IfAudit.rule .declaration (some .declaration))
    ?_ (by simp [IfAudit.rule]) ?_ rfl .done
  · exact IfAudit.permitted _ _ ⟨rfl,rfl⟩ (by intro k eq; cases eq; exact ⟨rfl,rfl⟩)
  · refine .word rfl (.word rfl (falseWeb (rest := rp :: (defTokens ++ elseT :: otherTokens))
      (.word rfl ?_)))
    exact functionArm (rest := elseT :: otherTokens) (.word rfl (otherArm (rest := []) .done))

def pair : Node := (locate (root parsed) [0,0,0,0,0]).get (by rfl)

theorem sibling_names (r : Realm) :
    (ScriptSyntax.scriptBody r {} parsed).map
      (fun p => (p.legacySites,p.variables.flatMap IR.VarDecl.names)) =
      .ok ([⟨Checks.IfAudit.path,Checks.Declarations.y⟩,
        ⟨Checks.IfAudit.otherPath,Checks.Declarations.y⟩],[]) := by rfl

private theorem emptyDeclaration (id : Node) (kw op cl lb rb : Grammar.Stream)
    (ts us vs ws : Grammar.Stream) (ρ σ τ υ : Env) (path : List Nat) :
    Hoistable.Children r opts n path
      (.production .FunctionDeclaration ts ρ [.terminal kw,id,.terminal op,
        .production .FormalParameters us σ [],.terminal cl,.terminal lb,
        .production .FunctionBody vs τ [.production .FunctionStatementList ws υ []],
        .terminal rb]) := by
  intro d shape _ _ _
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩ <;> cases shape
  exact ⟨{code := .empty},True.intro,rfl,rfl,rfl,rfl,rfl⟩

theorem pair_ready (leaf : s.tree = pair) : Ready r opts n y s .IfStatement := by
  constructor
  · intro ts ρ xs v
    have child := v.child
    rw [leaf] at child
    cases child
    unfold config base
    cases r.browser <;> cases scriptIsStrict n <;> exact ⟨_,rfl⟩
  · intro i pos ts ρ xs v
    have child := v.child
    rw [leaf] at child
    rcases pos with rfl | rfl <;> cases child
  · intro i pos ts ρ xs v _ _ _ _
    have child := v.child
    rw [leaf] at child
    rcases pos with rfl | rfl <;> cases child <;>
      exact emptyDeclaration _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The newline immediately before the else belongs to the inner if.
The only descendants at the next level are empty statements. -/
def inner : Node := (locate (root nested) [4,0]).get (by rfl)

private theorem expose (f : Focus c .Statement
    (.production .Statement ts ρ [.production k us σ xs]) path false t)
    (which : k = .IfStatement ∨ k = .EmptyStatement) :
    t.tree = .production k us σ xs := by
  cases f with
  | leaf => contradiction
  | next _ _ sub =>
    cases sub with
    | leaf => rfl
    | next m => rcases which with rfl|rfl <;> contradiction

private theorem child_shape (e : s.tree = root nested ∨ s.tree = inner)
    (p : Step r n s i x t) : t.tree = inner ∨ t.tree.symbol = some .EmptyStatement := by
  have found := p.visit.child
  have f := p.focus
  rcases e with h|h <;> rw [h] at found <;> rcases p.position with rfl|rfl <;> cases found
  · exact .inl (expose f (.inl rfl))
  · rw [expose f (.inr rfl)];exact .inr rfl
  · rw [expose f (.inr rfl)];exact .inr rfl

private theorem level (e : s.tree = root nested) (h : Below r n s t) :
    t.tree = root nested ∨ t.tree = inner := by
  induction h with
  | top => exact .inl e
  | more _ p kind ih =>
    rcases child_shape ih p with eq|wrong
    · exact .inr eq
    · rw [wrong] at kind;contradiction

theorem dangling_ready (leaf : s.tree = root nested) : NestedReady r opts n y s .IfStatement := by
  constructor
  · intro t h _ ts ρ xs v
    have child := v.child
    rcases level leaf h with e|e <;> rw [e] at child <;> cases child
    all_goals unfold config base; cases r.browser <;> cases scriptIsStrict n <;> exact ⟨_,rfl⟩
  · intro t h _ i pos ts ρ xs v
    have child := v.child
    rcases level leaf h with e|e <;> rw [e] at child <;> rcases pos with rfl|rfl <;> cases child
  · intro t h _ _ _ p which
    rcases child_shape (level leaf h) p with eq|eq <;> rw [eq] at which <;>
      rcases which with wrong|wrong <;> contradiction
  · intro t h _ _ _ p k _ sym noIf complex
    rcases child_shape (level leaf h) p with eq|eq <;> rw [eq] at sym <;> cases sym
    · exact False.elim (noIf rfl)
    · exact False.elim (complex (by decide))

theorem dangling_local (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .IfStatement) (leaf : s.tree = root nested) :
    Local r opts (config r (base r) n) y s :=
  local_of_nested ok req rfl (dangling_ready leaf)

theorem legacy_local (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .IfStatement) (leaf : s.tree = pair) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req rfl (pair_ready leaf)

/-- This particular source subtree cannot occur as a direct conditional
in a strict script or in a realm without the web-legacy production. -/
theorem excluded (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .IfStatement) (mode : r.browser = false ∨ scriptIsStrict n = true) :
    s.tree ≠ pair := by
  intro e
  have mem : ∃ child ∈ s.tree.children, child.symbol = some .FunctionDeclaration := by
    rw [e]
    exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),rfl⟩
  obtain ⟨_,m,sym⟩ := mem
  have allowed := legacy ok (target req) m sym
  rcases mode with h | h <;> simp [Permitted,config,base,h] at allowed

def read (tokens : Grammar.Stream) (annexB : Bool) : Option Bool :=
  let fields (t : Token) := (t.text,t.leading,t.lineBefore)
  match SourceDecision.totalAccepted .script {annexB} (tokens.flatMap fun t => t.leading ++ t.text) with
  | .yes n _ => some (n.span.map fields == tokens.map fields)
  | .no _ => none

#guard read Checks.IfAudit.nestedTokens false == some true
#guard read pairTokens true == some true

end Checks.ConditionalSupport
