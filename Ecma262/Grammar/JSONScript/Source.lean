module

public import Ecma262.Grammar.Traversal
public import Ecma262.Grammar.SupplementalFailure
public import Ecma262.Grammar.SourceCode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.JSONScript

/-- The syntactic wrapper has exactly one ExpressionStatement. No
subtree introduces declarations, bindings, functions or private names. -/
def sourceAllowed : NT → Bool
  | .FunctionDeclaration | .FunctionExpression | .GeneratorDeclaration | .GeneratorExpression
  | .AsyncFunctionDeclaration | .AsyncFunctionExpression | .AsyncGeneratorDeclaration
  | .AsyncGeneratorExpression | .GeneratorMethod | .AsyncGeneratorMethod
  | .ArrowFunction | .AsyncArrowFunction | .MethodDefinition | .AsyncMethod
  | .ClassTail | .FunctionBody | .ClassStaticBlockBody | .ModuleBody
  | .ForInOfStatement | .ForStatement | .DoWhileStatement | .WhileStatement | .Catch
  | .LexicalDeclaration | .UsingDeclaration | .AwaitUsingDeclaration | .VariableDeclaration
  | .BindingIdentifier | .LabelIdentifier | .WithStatement | .LabelledItem | .IfStatement
  | .Block | .CaseBlock | .CaseClause | .DefaultClause | .NewTarget | .PrivateIdentifier
  | .ClassBody | .ClassElement | .ClassDeclaration | .ClassExpression
  | .FieldDefinition | .ClassElementList | .ClassElementName | .IdentifierName
  | .SuperProperty | .ArrowParameters | .AsyncArrowHead | .ComputedPropertyName => false
  | _ => true

def singleSourceChild (nodes : List Node) (nt : NT) : Bool :=
  match nodes with
  | [.production k ..] => k == nt
  | _ => false

def sourceWrapper (nt : NT) (nodes : List Node) : Bool :=
  match nt with
  | .Script => singleSourceChild nodes .ScriptBody
  | .ScriptBody => singleSourceChild nodes .StatementList
  | .StatementList => singleSourceChild nodes .StatementListItem
  | .StatementListItem => singleSourceChild nodes .Statement
  | .Statement => singleSourceChild nodes .ExpressionStatement
  | _ => true

def lexicalNT (nt : NT) : Bool :=
  nt == .SourceCharacter || nt == .LineTerminatorSequence || nt == .CodePoint ||
    (NT.NullLiteral.ctorIdx ≤ nt.ctorIdx && nt.ctorIdx ≤ NT.Hex4Digits.ctorIdx)

def safeChild : Node → Bool
  | .production nt .. => !lexicalNT nt
  | .token .. => true
  | n@(.terminal _) => !(Contains.instanceOf n (.terminal "super"))

def LocalSource (node : Node) : Prop :=
  (match node with
  | .terminal _ => true
  | .token nt .. => lexicalNT nt
  | .production nt _ _ nodes =>
    sourceAllowed nt && sourceWrapper nt nodes &&
      (lexicalNT nt || nodes.all safeChild)) = true

inductive SourceOnly : Node → Prop where
  | lift (ok : LocalSource n) (children : ∀ x ∈ n.children, SourceOnly x) : SourceOnly n


namespace SourceOnly
open Supplemental
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem here (h : SourceOnly n) : LocalSource n := by cases h; assumption
theorem child (h : SourceOnly n) : ∀ x ∈ n.children, SourceOnly x := by cases h; assumption

theorem lexical_allowed {k : NT} (lex : lexicalNT k = true) : sourceAllowed k = true := by
  cases k <;> first | rfl | contradiction

theorem allowed (h : SourceOnly n) (symbol : n.symbol = some k) : sourceAllowed k = true := by
  have ok := h.here
  cases n with
  | terminal => contradiction
  | token => cases symbol; exact lexical_allowed ok
  | production =>
    cases symbol
    simp only [LocalSource,Bool.and_eq_true] at ok
    exact ok.1.1

theorem avoids (h : SourceOnly n) {k : NT} (bad : sourceAllowed k = false) :
    n.symbol ≠ some k := fun eq => by rw [h.allowed eq] at bad; contradiction

theorem sole (h : SourceOnly n) (symbol : n.symbol = some k)
    (nonlex : lexicalNT k = false)
    (wrapper : ∀ xs, sourceWrapper k xs = singleSourceChild xs nt) :
    ∃ a b d e f, n = .production k a b [.production nt d e f] ∧
      SourceOnly (.production nt d e f) := by
  have ok := h.here
  cases n with
  | terminal => contradiction
  | token =>
    cases symbol
    change lexicalNT k = true at ok
    rw [nonlex] at ok
    contradiction
  | production k' ts env xs =>
    cases symbol
    simp only [LocalSource,Bool.and_eq_true] at ok
    have shape := ok.1.2
    rw [wrapper] at shape
    unfold singleSourceChild at shape
    split at shape
    · obtain rfl := beq_iff_eq.mp shape
      exact ⟨_,_,_,_,_,rfl,h.child _ (.head _)⟩
    · contradiction

/-- Recover the wrapper directly from the production restrictions. This
makes both the declaration and the label checks reduce to the rules for an
expression statement without inspecting arbitrary JSON subexpressions. -/
theorem bodyShape (h : SourceOnly n) (body : n.symbol = some .ScriptBody) :
    ∃ ts env ts₁ ρ₁ ts₂ ρ₂ ts₃ ρ₃ ts₄ ρ₄ kids,
      n = .production .ScriptBody ts env [.production .StatementList ts₁ ρ₁
      [.production .StatementListItem ts₂ ρ₂ [.production .Statement ts₃ ρ₃
      [.production .ExpressionStatement ts₄ ρ₄ kids]]]] := by
  obtain ⟨_,_,_,_,_,rfl,s⟩ := h.sole (nt := .StatementList) body rfl (fun _ => rfl)
  obtain ⟨_,_,_,_,_,eq,t⟩ := s.sole (k := .StatementList) (nt := .StatementListItem) rfl rfl (fun _ => rfl)
  cases eq
  obtain ⟨_,_,_,_,_,eq,u⟩ := t.sole (k := .StatementListItem) (nt := .Statement) rfl rfl (fun _ => rfl)
  cases eq
  obtain ⟨_,_,_,_,_,eq,_⟩ := u.sole (k := .Statement) (nt := .ExpressionStatement) rfl rfl (fun _ => rfl)
  cases eq
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩

theorem bodyValid (h : SourceOnly n) (body : n.symbol = some .ScriptBody) (cfg : Config) :
    validStatementNode cfg false false n = .ok () ∧ validLabelsFor cfg n = true ∧
      SourceCode.checkScope n = .ok () := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h.bodyShape body
  exact ⟨rfl,rfl,rfl⟩

theorem walk (h : SourceOnly n) (check : Bool → Node → ModuleResult Unit)
    (ok : ∀ node, SourceOnly node → ∀ strict, check strict node = .ok ()) (outer : Bool) :
    forEachWithMode outer n check = .ok () := by
  exact Traversal.walk h (fun ok => ok.child) check ok outer

theorem checkStatement (h : SourceOnly n) (cfg : Config) :
    validStatementNode cfg false false n = .ok () := by
  by_cases script : n.symbol = some .ScriptBody
  · exact (h.bodyValid script cfg).1
  unfold validStatementNode
  cases s : n.symbol with
  | none => rfl
  | some nt =>
    have good := h.allowed s
    cases nt <;> first | rfl | contradiction

theorem statements (h : SourceOnly n) (stable : normalizeEquivalentCovers n = n)
    (refined : fullyRefined n = true) : validStatements {} false false n = .ok () := by
  unfold validStatements
  simp only [stable,refined,↓reduceIte]
  apply h.walk
  intro node ok strict
  simp only [ok.checkStatement]
  cases s : node.symbol with
  | none => rfl
  | some k =>
    have good := ok.allowed s
    cases k <;> first | rfl | try contradiction
    simp only [(ok.bodyValid s {strict}).2.1,↓reduceIte]
    rfl

theorem function (h : SourceOnly n) (cfg : Config) :
    SourceCode.checkFunction cfg n = .ok () := by
  unfold SourceCode.checkFunction GeneratorDefinition.isGenerator
  cases s : n.symbol with
  | none => rfl
  | some nt =>
    have good := h.allowed s
    cases nt <;> first | rfl | contradiction

theorem checkedTree (h : SourceOnly n)
    (stable : normalizeEquivalentCovers n = n) (refined : fullyRefined n = true)
    (expressions : ExpressionErrors.check {} false true n = .ok ()) :
    SourceCode.checkTreeMode {} {} n true = .ok () := by
  have stmt := h.statements stable refined
  unfold SourceCode.checkTreeMode
  simp only [stable,refined,↓reduceIte,expressions,stmt,bind,Except.bind]
  apply h.walk
  intro node ok strict
  split
  · rename_i eq
    exact (ok.avoids (k := .FunctionBody) rfl eq).elim
  · rename_i eq
    exact (ok.avoids (k := .ClassTail) rfl eq).elim
  · exact ok.function _


private theorem zip_map_entry {α : Type} {x : Node} {v : α} {f : Node → α}
    (ys : List Node) (mem : (x,v) ∈ ys.zip (ys.map f)) : x ∈ ys ∧ v = f x := by
  induction ys with
  | nil => contradiction
  | cons y ys tail =>
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|m
    · exact ⟨.head _,rfl⟩
    exact ⟨.tail _ (tail m).1,(tail m).2⟩

open Contains in
private theorem search_absent (k : NT) (ok : sourceAllowed k)
    (xs : Children) {s : GrammarSymbol}
    (query : s = .terminal "super" ∨ s = .nt .NewTarget)
    (idName : has xs .IdentifierName = false)
    (method : has xs .MethodDefinition = false)
    (absent : (xs.any fun (child,r) => instanceOf child s || r.found) = false) :
    search s k xs = false := by
  cases k <;> first | contradiction | exact absent | skip
  all_goals
    rcases query with rfl|rfl <;>
      simp only [search,idName,method,absent,ordinaryOrGenerator] <;>
      first | exact absent | rfl

open Contains in
private theorem noInstance (h : SourceOnly n) (safe : safeChild n)
    (query : s = .terminal "super" ∨ s = .nt .NewTarget) :
    instanceOf n s = false := by
  rcases query with rfl|rfl
  · cases n with
    | production | token => rfl
    | terminal => simpa [safeChild] using safe
  · simp [instanceOf,h.avoids (k := .NewTarget) rfl]

open Contains in
/-- These two grammatical queries never enter a token’s lexical subtree.
An arbitrary occurrence of the spelling in a JSON string is harmless. -/
theorem absent (h : SourceOnly n) (safe : safeChild n)
    (query : s = .terminal "super" ∨ s = .nt .NewTarget) :
    containsSymbol n s = false := by
  induction h with
  | @lift n ok children ih =>
    cases n with
    | terminal | token => rfl
    | production k ts env xs =>
      simp only [LocalSource,Bool.and_eq_true,Bool.or_eq_true] at ok
      have notLex : lexicalNT k = false := by simpa [safeChild] using safe
      have secure := List.all_eq_true.mp (ok.2.resolve_left (by simp [notLex]))
      let answers := xs.zip (xs.map (Node.fold (foldStep s)))
      have each {x : Node} {v : Contains.Result} (mem : (x,v) ∈ answers) :
          SourceOnly x ∧ safeChild x = true ∧ v.found = false := by
        obtain ⟨xin,rfl⟩ := zip_map_entry xs mem
        exact ⟨children x xin,secure x xin,ih x xin (secure x xin)⟩
      have none (nt : NT) (bad : sourceAllowed nt = false) : has answers nt = false := by
        apply List.any_eq_false.mpr
        intro ⟨x,v⟩ mem
        simp [(each mem).1.avoids bad]
      unfold containsSymbol
      rw [Node.fold,fold_children]
      apply search_absent k ok.1.1 answers query (none _ rfl) (none _ rfl)
      apply List.any_eq_false.mpr
      intro ⟨x,v⟩ mem
      obtain ⟨localOk,secureChild,missing⟩ := each mem
      simp [localOk.noInstance secureChild query,missing]


theorem privateValid (h : SourceOnly n) (names : List JSString) :
    allPrivateIdentifiersValid n names = true := by
  induction h generalizing names with
  | @lift n ok children ih =>
    cases n with
    | terminal | token => rfl
    | production k ts env xs =>
      have allowedK := (SourceOnly.lift ok children).allowed (k := k) rfl
      have plain : ((xs.map allPrivateIdentifiersValid).all fun visit => visit names) = true := by
        simp only [List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
        rintro _ x mem rfl
        exact ih x mem names
      have keys : ((xs.zip (xs.map allPrivateIdentifiersValid)).all fun (c,visit) =>
          if c.symbol == some .PrivateIdentifier then
            (identifierStringValue c).any names.contains else visit names) = true := by
        apply List.all_eq_true.mpr
        intro ⟨x,visit⟩ mem
        obtain ⟨xin,rfl⟩ := zip_map_entry xs mem
        simp [(children x xin).avoids (k := .PrivateIdentifier) rfl,ih x xin names]
      unfold allPrivateIdentifiersValid
      rw [Node.fold,fold_children]
      cases k <;> first | contradiction | exact plain | exact keys

theorem topLevel (h : SourceOnly n) (script : n.symbol = some .Script) :
    SourceCode.checkTopLevel .script n = .ok () := by
  obtain ⟨_,_,ts,env,kids,rfl,b⟩ := h.sole (nt := .ScriptBody) script rfl (fun _ => rfl)
  have scope := (b.bodyValid rfl {}).2.2
  have noSuper := b.absent rfl (s := .terminal "super") (.inl rfl)
  have noTarget := b.absent rfl (s := .nt .NewTarget) (.inr rfl)
  simp only [SourceCode.checkTopLevel,scope,noSuper,noTarget,containsNonterminal,b.privateValid]
  rfl

/-- ParseJSON performs all of the Script checks. Its one distinct mode is
already reflected in the object-literal expression certificate. -/
theorem checked (h : SourceOnly n) (script : n.symbol = some .Script)
    (stable : normalizeEquivalentCovers n = n) (refined : fullyRefined n = true)
    (prologue : prologueCandidates n = [none])
    (expressions : ExpressionErrors.check {} false true n = .ok ()) :
    SourceCode.checkMode .script {} n true = .ok () := by
  have mode : (SourceCode.Entry.origin .script).initial n = false := by
    change hasUseStrictDirective n = false
    rw [hasUseStrictDirective,directivePrologue,prologue]
    rfl
  unfold SourceCode.checkMode
  simp only [mode]
  change (do SourceCode.checkTreeMode {} {} n true; SourceCode.checkTopLevel .script n) = _
  rw [h.checkedTree stable refined expressions,h.topLevel script]
  rfl

end SourceOnly

end Ecma262.Grammar.JSONScript
