module

public import Ecma262.Runtime.ModuleCoverage.Blocks
public import Ecma262.Runtime.ModuleCoverage.Branches
public import Ecma262.Runtime.StatementAudit.SwitchCore.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Switch
open Grammar SourceCode AnnexC ScriptSyntax ExportAudit
open ExpressionCoverage (Within)
open StatementAudit (Focus Site Origin Direct Items Order)
open StatementAudit.Switch (Inputs Clean allParts compiled web result)
open LoopAudit
open Grammar.Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c cfg : Config}
    {s : Site} {a : Article} {articles : List Article} {i : Nat} {path pos : List Nat}
    {k : NT} {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys : List Node}

abbrev Agrees := StatementAudit.Switch.Good

private theorem focused (p : Focus c k y pos tail s) : Within y s.tree := by
  induction p with
  | leaf => exact .self _
  | next _ _ _ ih => exact (ExpressionCoverage.child (.head _)).position.trans ih


private def bareBreak : Node → Bool
  | .production .StatementListItem _ _ [.production .Statement _ _ [.production .BreakStatement _ _ xs]] =>
    match xs with
    | [.terminal _,.terminal _] => true
    | _ => false
  | _ => true

def simple : Node → Bool := Node.fold fun node below =>
  if node.symbol == some .StatementListItem then StatementAudit.Switch.simpleItemTest node && bareBreak node
  else below.all id

private theorem descend (test : simple (.production .StatementList ts ρ xs) = true)
    (mem : x ∈ xs) : simple x = true := by
  unfold simple at test
  rw [Node.fold,Supplemental.fold_children] at test
  change (xs.map simple).all id = true at test
  exact List.all_eq_true.mp test _ (List.mem_map_of_mem mem)

private theorem pass (d : Direct x path y pos)
    (p : Focus c .StatementListItem y pos false s) (test : simple x = true) :
    StatementAudit.Switch.simpleItemTest y = true ∧ bareBreak y = true := by
  have each : simple y = true := by
    clear p
    induction d with
    | first => exact descend test (.head _)
    | prior _ ih => exact ih (descend test (.head _))
    | last => exact descend test (.tail _ (.head _))
  obtain ⟨_,_,_,rfl⟩ := p.production
  exact Bool.and_eq_true_iff.mp each

def One (r : Realm) (opts : Options) (y : Node) (s : Site) :=
  ∃ p, compile r opts s.tree s.path (ModuleBody.cfg r) s.tail = .ok (.body p) ∧ Agrees (scopes y) [p]

private theorem jump (p : Focus c .StatementListItem y pos false s)
    (sym : s.tree.symbol = some .BreakStatement) (bare : bareBreak y = true) :
    One r opts y s := by
  obtain ⟨_,_,xs,eq⟩ := p.actual sym
  cases p.immediatePath (by decide) eq
  simp only [bareBreak] at bare
  split at bare
  · exact ⟨{code := .break none,freeBreak := true},by rw [eq,p.not_tail rfl];rfl,
      ⟨.same {},rfl,rfl,rfl⟩,by simp [Clean]⟩
  · contradiction

private theorem simpleItem (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n s.tree) (supply : Operands.Supply r opts n)
    (p : Focus c .StatementListItem y pos false s) (sym : s.tree.symbol = some k)
    (kind : k ∈ StatementAudit.simpleKinds) (origin : Origin c s.tree) :
    One r opts y s := by
  obtain ⟨_,_,_,eq⟩ := p.actual sym
  have target := p.immediatePath (List.mem_append_left _ kind) eq
  rw [eq] at origin loc
  obtain ⟨_,found⟩ := loc
  obtain ⟨a,action⟩ := Simple.action_with ok found (origin.simple kind) supply s.path
  refine ⟨StatementAudit.plain a,by rw [eq,p.not_tail rfl];exact action.compiled,?_,by simp [Clean,StatementAudit.plain]⟩
  cases target with
  | base => contradiction
  | item =>
    simp only [StatementAudit.simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> exact ⟨.same {},rfl,rfl,rfl⟩

private theorem variablePart (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n s.tree) (supply : Operands.Supply r opts s.tree)
    (p : Focus c .StatementListItem y pos false s) (sym : s.tree.symbol = some .VariableStatement) :
    One r opts y s := by
  obtain ⟨_,_,_,leaf⟩ := p.actual sym
  have site := Blocks.declarationSite ok loc supply
  rw [leaf] at site
  obtain ⟨_,_,_,_,_,rfl,word,_⟩ := StatementAudit.Bindings.var_shape (site.input ok).generated
  obtain ⟨items,code,scope⟩ := Blocks.entries ok (site.child (.tail _ (.head _))) (1::s.path)
  refine ⟨ScriptSyntax.variables true items,?_,?_,by simp [Clean,ScriptSyntax.variables]⟩
  · rw [leaf,p.not_tail rfl]
    exact (DeclarationAudit.compile_var word code).2
  · cases p.immediatePath (by decide) leaf
    exact StatementAudit.Blocks.variable_normal scope


open DeclarationAudit (Entries names Head disposing lexicalBody)
variable {kind : Declarations.Kind} {items : BindingList} {semi : Grammar.Stream}

private theorem regular (shape : Head kind x) (normal : disposing kind = false)
    (parts : Entries r opts (ModuleBody.cfg r) (1::path) false (.production .BindingList us σ ys) items)
    (valid : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ
      [x,.production .BindingList us σ ys,.terminal semi]) = .ok ()) :
    let decl := Node.production .LexicalDeclaration ts ρ [x,.production .BindingList us σ ys,.terminal semi]
    boundNames decl = .ok (names items) ∧
      DeclarationAudit.compile r opts (ModuleBody.cfg r) path decl =
        .ok (.body (lexicalBody true kind items)) := by
  let list := Node.production .BindingList us σ ys
  let decl := Node.production .LexicalDeclaration ts ρ [x,list,.terminal semi]
  have same : DeclarationAudit.tree kind ts ρ ρ x list semi = decl := by
    cases kind <;> first | rfl | contradiction
  have good := DeclarationAudit.local_guard (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) (r := r) (opts := opts) (cfg := ModuleBody.cfg r) shape parts.attributes
  rw [same] at good
  have checked : DeclarationAudit.localCheck r opts (ModuleBody.cfg r) decl = .ok () := valid
  rw [checked] at good
  have pass : DeclarationAudit.accepted kind items = true := by
    split at good <;> first | assumption | contradiction
  have indexed : Entries r opts (ModuleBody.cfg r) (DeclarationAudit.listPath kind path)
      false list items := by rw [DeclarationAudit.listPath,normal];exact parts
  have run := DeclarationAudit.compile_lexical (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) shape indexed
  have bound := (DeclarationAudit.lexical_names (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) shape parts.attributes).1
  rw [same] at bound
  rw [same,pass] at run
  exact ⟨bound,run⟩


private theorem lexicalPart (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n s.tree) (supply : Operands.Supply r opts s.tree)
    (p : Focus c .StatementListItem y pos false s) (sym : s.tree.symbol = some .LexicalDeclaration)
    (clear : StatementErrors.containsUsing y = false) : One r opts y s := by
  obtain ⟨_,_,_,_,rfl⟩ := StatementAudit.Bindings.lexical_wrapper p sym
  change ((StatementErrors.containsUsing s.tree || false) || false) = false at clear
  simp only [Bool.or_false] at clear
  obtain ⟨ts,ρ,xs,leaf⟩ := p.actual sym
  have site := Blocks.declarationSite ok loc supply
  rw [leaf] at site clear loc
  obtain ⟨_,found⟩ := loc
  have valid : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ xs) = .ok () :=
    (module_at ok found).statement
  obtain ⟨_,_,_,_,_,_,rfl,normal,shape,_⟩ := StatementAudit.Bindings.lexical_shape (site.input ok).generated clear
  obtain ⟨items,parts⟩ := Bindings.entries (v := false) ok (site.child (.tail _ (.head _))) (1::s.path)
  obtain ⟨bound,run⟩ := regular shape normal parts valid
  unfold One
  rw [leaf,p.not_tail rfl]
  exact ⟨_,run,StatementAudit.Blocks.lexical_normal bound,by simp [Clean,lexicalBody,normal]⟩

private theorem item (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n x) (supply : Operands.Supply r opts n)
    (d : Direct x path y pos) (p : Focus (ModuleBody.cfg r) .StatementListItem y pos false s)
    (origin : Origin (ModuleBody.cfg r) s.tree)
    (test : simple x = true) (clear : StatementErrors.containsUsing y = false) :
    One r opts y s := by
  obtain ⟨item,bare⟩ := pass d p test
  have here := loc.trans ((Ecma262.Runtime.ModuleCoverage.Blocks.direct d).trans (focused p))
  have below : Operands.Supply r opts s.tree := fun z atZ => supply z (here.trans atZ)
  obtain ⟨_,_,_,k,_,sym⟩ := p.location
  cases StatementAudit.Switch.chosen p item sym with
  | simple kind => exact simpleItem ok here supply p sym kind origin
  | jump eq => subst k; exact jump p sym bare
  | variableItem eq => subst k; exact variablePart ok here below p sym
  | lexicalItem eq => subst k; exact lexicalPart ok here below p sym clear
  | blockItem eq good =>
    subst k
    obtain ⟨_,_,_,_,_,ps,eq,names,closed,run⟩ :=
      Blocks.compileBlock ok here origin sym below good s.path
    refine ⟨StatementAudit.Blocks.result (StatementAudit.Blocks.legacy r (ModuleBody.cfg r)) ps,
      by rw [p.not_tail rfl]; exact run,?_,?_⟩
    · cases p.immediatePath (by decide) eq
      exact StatementAudit.Blocks.innerNames names
    · simp only [Clean,List.forall_mem_singleton]
      exact ⟨closed.flags.2,rfl⟩

open StatementAudit (read compiled_iff)
variable {sites : List Site}

private theorem gatherItems (form : Order c x path flag sites)
    (ready : ∀ z pos child, Direct x path z pos → Focus c .StatementListItem z pos false child →
      ∃ p, compile r opts child.tree child.path cfg child.tail = .ok (.body p) ∧ Agrees (scopes z) [p])
    (off : flag = false) :
    ∃ ps, sites.mapM (StatementAudit.read r opts cfg) = .ok ps ∧ Agrees (scopes x) ps := by
  induction form with
  | first one =>
    subst_vars
    obtain ⟨p,ok,names⟩ := ready _ _ _ .first one
    obtain ⟨_,_,_,rfl⟩ := one.production
    exact ⟨[p],compiled_iff.mpr (.cons ok .nil),names⟩
  | more prior item ih =>
    subst_vars
    obtain ⟨ps,ok,names⟩ := ih (fun y i s found => ready y i s (.prior found)) rfl
    obtain ⟨p,end',last⟩ := ready _ _ _ .last item
    obtain ⟨_,_,_,rfl⟩ := prior.production
    obtain ⟨_,_,_,rfl⟩ := item.production
    exact ⟨ps ++ [p],Order.append ok end',names.append last⟩



theorem list (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n (.production .StatementList ts ρ xs))
    (supply : Operands.Supply r opts n)
    (test : simple (.production .StatementList ts ρ xs) = true)
    (off : ρ .Return = false)
    (no : StatementErrors.containsUsing (.production .StatementList ts ρ xs) = false)
    (path : List Nat) :
    ∃ ps, compile r opts (.production .StatementList ts ρ xs) path (ModuleBody.cfg r) false =
      .ok (.items ps) ∧ Agrees (scopes (.production .StatementList ts ρ xs)) ps := by
  have form : Items (ModuleBody.cfg r) (Origin (ModuleBody.cfg r)) (.production .StatementList ts ρ xs) := by
    obtain ⟨_,found⟩ := loc
    have retained := Expressions.retained ok.parsed found
    have called : StatementAudit.Called (ModuleBody.cfg r) (.production .StatementList ts ρ xs) := by
      generalize eq : Node.production .StatementList ts ρ xs = t at retained ⊢
      cases retained with
      | make lic step mask => exact .mk lic step mask
    obtain ⟨_,_,_,_,_,lic,step,eq⟩ := (called.origin off (by decide)).invert
    rw [eq]
    exact (StatementAudit.items lic off).restored step _
  obtain ⟨_,ord⟩ := StatementAudit.order form path false
  rw [ord.value]
  obtain ⟨ps,done,good⟩ := gatherItems (r := r) (opts := opts) (cfg := ModuleBody.cfg r)
    ord (fun _ _ _ d p => item ok loc supply d p (p.evidence (d.generated form)) test (Ecma262.Runtime.StatementAudit.Direct.containsUsing_false d no)) rfl
  rw [done]
  exact ⟨ps,rfl,good⟩

end Ecma262.Runtime.ModuleCoverage.Switch
