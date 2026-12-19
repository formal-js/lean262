module

public import Ecma262.Runtime.SourceBounds.Script

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceBounds
open Grammar Grammar.ASI Grammar.JSONScript Grammar.SourceCode Grammar.Supplemental

set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

/-- The Script callback, including the ordinary object-literal
rule. A ParseJSON certificate alone would not establish this. -/
def checkAt (web strict : Bool) (node : Node) : ModuleResult Unit := do
  unless validExpressionNode strict false web node do throw .syntaxError
  ExpressionErrors.checkPrimary strict false false node

private def visit (web : Bool) (node : Node) (below : List (Bool → Bool → ModuleResult Unit))
    (outer pending : Bool) : ModuleResult Unit := do
  let strict := StrictMode.mode outer node
  checkAt web strict node
  for (child, walk) in node.children.zip below do
    walk (strict || StrictMode.childStrict pending node child)
      (if strict then false else StrictMode.pendingArrow node child)

def Checked (n : Node) : Prop :=
  ∀ web a b, n.fold (visit web) a b = .ok ()

def Good (xs : List Node) := ∀ x ∈ xs, Checked x

theorem Checked.lift {n : Node}
    (ok : ∀ web strict, checkAt web strict n = .ok ()) (children : Good n.children) :
    Checked n := by
  intro web a b
  have many (xs : List Node) (steps : Good xs) :
      (do
        for (child, run) in xs.zip (xs.map (Node.fold (visit web))) do
          let strict := StrictMode.mode a n
          run (strict || StrictMode.childStrict b n child)
            (if strict then false else StrictMode.pendingArrow n child) : ModuleResult Unit) =
        .ok () := by
    induction xs with
    | nil => rfl
    | cons x xs tail =>
      have atHead := steps x (.head _) web
      simp only [List.map_cons,List.zip_cons_cons,List.forIn_cons,atHead]
      exact tail (fun m mem => steps m (.tail _ mem))
  have shape : n.fold (visit web) = visit web n (n.children.map (Node.fold (visit web))) := by
    cases n <;> simp only [Node.fold,Node.children,fold_children,List.map_nil]
  rw [shape]
  unfold visit
  simp only [ok]
  exact many _ children

theorem Good.cons (first : Checked x) (others : Good xs) : Good (x::xs) :=
  List.forall_mem_cons.mpr ⟨first,others⟩

theorem Checked.terminal (ts : Grammar.Stream) : Checked (.terminal ts) := by
  intro _ _ _
  rfl

def lexOnly : Atom → Bool
  | .token .. => false
  | .call nt _ => lexicalNT nt
  | .opt a => lexOnly a
  | _ => true

theorem closure (nt : NT) :
    (!lexicalNT nt || (productions {} nt).all fun r => r.rhs.all lexOnly) = true := by
  cases nt <;> rfl

theorem lexical_production (h : lexicalNT nt) (ts : Grammar.Stream) (env : Env)
    (kids : List Node) (ok : Good kids) : Checked (.production nt ts env kids) := by
  refine Checked.lift ?_ ok
  intro web strict
  cases nt <;> first | rfl | contradiction

theorem lex_cons : (a::as).all lexOnly ↔ lexOnly a ∧ as.all lexOnly := by simp

theorem lexical_forest (d : Derivation {} (productions {}) env body start finish)
    (ok : body.all lexOnly) : Good d.forest := by
  induction d with
  | done => simp [Good,Derivation.forest]
  | chars _ _ ih | char _ _ ih | word _ _ ih =>
    exact .cons (.terminal _) (ih (lex_cons.mp ok).2)
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (lex_cons.mp ok).2
  | take _ ih => exact ih (lex_cons.mpr (lex_cons.mp ok))
  | @call nt r _ _ _ _ _ _ rule _ _ _ _ inside next =>
    obtain ⟨a,b⟩ := lex_cons.mp ok
    change lexicalNT _ = true at a
    have all := closure nt
    rw [a] at all
    exact .cons (lexical_production a _ _ _ (inside (List.all_eq_true.mp all _ rule))) (next b)
  | token => have bad := (lex_cons.mp ok).1; contradiction

theorem Checked.single
    (ok : ∀ web strict, checkAt web strict (.production nt ts env [x]) = .ok ())
    (child : Checked x) : Checked (.production nt ts env [x]) :=
  .lift ok (.cons child (by simp [Good]))

variable {n : Nat}

theorem string_valid (t : Token) (x : Node) (strict : Bool) (h : validString strict x) :
    validString strict (.token .StringLiteral t [x]) = true := by
  unfold validString at h ⊢
  simpa only [Node.contains,Node.fold,Node.foldChildren,Node.symbol,List.any_cons,List.any_nil,
    id_eq,Bool.or_false,Bool.false_or,
    show (some NT.StringLiteral == some NT.LegacyOctalEscapeSequence) = false from rfl,
    show (some NT.StringLiteral == some NT.NonOctalDecimalEscapeSequence) = false from rfl] using h

theorem tokenChecked (p : Quotation n) (valid : ∀ s, validString s (root p))
    (ρ : Env) : Checked (.token .StringLiteral (value n) (Build.lexical p ρ).forest) := by
  refine Checked.lift ?_ (lexical_forest (Build.lexical p ρ) rfl)
  rw [Build.lexical_forest]
  intro web strict
  have safe := string_valid (value n) (root p) strict (valid strict)
  simp only [checkAt,validExpressionNode,ExpressionErrors.checkPrimary,safe]
  rfl

theorem expressions (p : Quotation n) (valid : ∀ s, validString s (root p)) :
    Checked (tree p) := by
  unfold tree
  rw [Build.root_parse]
  have item (ρ : Env) (tail : Grammar.Stream) : Checked ((element p).node ρ tail) := by
    iterate 21 apply Checked.single (by intros; rfl)
    exact tokenChecked p valid _
  have expr (ρ : Env) (tail : Grammar.Stream) : Checked ((array p).node ρ tail) := by
    unfold array Build.expression Build.asArray Build.assignment Build.unary
    iterate 21 apply Checked.single (by intros; rfl)
    simp only [Build.array]
    rw [Complete.forest_mpr (by simp),Complete.forest_mpr (by simp),Complete.forest_mpr (by simp)]
    exact .lift (by intros; rfl) (.cons (.terminal _) (.cons
      (.single (by intros; rfl) (item _ _)) (.cons (.terminal _) (by simp [Good,Derivation.forest]))))
  iterate 5 apply Checked.single (by intros; rfl)
  exact .lift (by intros; rfl) (.cons (expr _ _) (.cons (.terminal _) (by simp [Good,Derivation.forest])))


theorem statements {t : Node} (h : Certificate t) (f : Features) :
    validStatements {} f.callTargets f.catchVariables t = .ok () := by
  have atNode {m : Node} (ok : SourceOnly m) (cfg : Config) :
      validStatementNode cfg f.callTargets f.catchVariables m = .ok () := by
    by_cases script : m.symbol = some .ScriptBody
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok.bodyShape script
      rfl
    unfold validStatementNode
    cases s : m.symbol with
    | none => rfl
    | some nt =>
      have good := ok.allowed s
      cases nt <;> first | rfl | contradiction
  unfold validStatements
  simp only [h.stable,h.refined,↓reduceIte]
  apply h.source.walk
  intro node ok strict
  simp only [atNode ok]
  cases s : node.symbol with
  | none => rfl
  | some k =>
    have good := ok.allowed s
    cases k <;> first | rfl | try contradiction
    simp only [(ok.bodyValid s {strict}).2.1,↓reduceIte]
    rfl

/-- Source validation for the Script entry, with arbitrary call-target
and catch-variable options. The Lexed proof used the core grammar. -/
theorem accepted (p : Quotation n) (valid : ∀ s, validString s (root p))
    (f : Features) (core : f.annexB = false) : Accepted .script f (source n) (tree p) := by
  have h := certificate p
  have cfg : Entry.config .script f = {} := by simp [Entry.config,core,Entry.goal]
  have mode : (Entry.origin .script).initial (tree p) = false := h.sloppy
  have expr : ExpressionErrors.check {} f.callTargets false (tree p) = .ok () := by
    unfold ExpressionErrors.check
    simp only [h.stable,h.refined,h.sloppy,↓reduceIte]
    exact expressions p valid _ _ false
  have checks : checkTreeMode {} f (tree p) false = .ok () := by
    unfold checkTreeMode
    simp only [h.stable,h.refined,↓reduceIte,expr,statements h f,bind,Except.bind]
    apply h.source.walk
    intro node ok strict
    split
    · rename_i eq
      exact (ok.avoids (k := .FunctionBody) rfl eq).elim
    · rename_i eq
      exact (ok.avoids (k := .ClassTail) rfl eq).elim
    · exact ok.function _
  constructor
  · rw [cfg]
    exact parsed p
  · unfold check checkMode
    rw [cfg,mode]
    change (do checkTreeMode {} f (tree p) false; checkTopLevel .script (tree p)) = _
    rw [checks,h.source.topLevel (by unfold tree; rw [Build.root_parse]; rfl)]
    rfl
  · rw [cfg,mode]
    exact ⟨expr,Certificate.no_regexp h.regular _⟩

end Ecma262.Runtime.SourceBounds
