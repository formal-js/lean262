module

public import Ecma262.Runtime.ModuleCoverage.Blocks.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Blocks
open Grammar SourceCode ScriptSyntax
open ExpressionCoverage (Within)
open StatementAudit (Focus Site Origin Direct Items)
open StatementAudit.Blocks (Normal Part Closed lex vars result)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r : Realm} {opts : Options} {src : Source} {c : Config}
    {n top x y : Node} {s : Site} {k : NT} {ts us vs a b : Grammar.Stream}
    {ρ σ τ : Env} {xs ys : List Node} {path pos : List Nat} {ps : List ScriptBody}

open ExportAudit
open StatementAudit.Blocks (simpleTree legacy)
variable {a' : Article} {articles : List Article} {i : Nat}

private theorem focused (p : Focus c k y pos tail s) : Within y s.tree := by
  induction p with
  | leaf => exact .self _
  | next _ _ _ ih => exact (ExpressionCoverage.child (.head _)).position.trans ih

theorem direct (d : Direct x path y pos) : Within x y := by
  induction d with
  | first => exact (ExpressionCoverage.child (.head _)).position
  | prior _ ih => exact (ExpressionCoverage.child (.head _)).position.trans ih
  | last => exact (ExpressionCoverage.child (.tail _ (.head _))).position

private theorem blockTest (test : simpleTree (.production .BlockStatement ts ρ [x]) = true) :
    simpleTree x = true := by
  change (simpleTree x && true) = true at test
  exact (Bool.and_eq_true_iff.mp test).1

/-- The compiler's reversed path starts at the module-item index,
while the source occurrence still goes through ModuleBody and its list.
These need not be the same address. -/
theorem compileBlock {x : Node} (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n x) (origin : Origin (ModuleBody.cfg r) x)
    (tag : x.symbol = some .BlockStatement)
    (supply : Operands.Supply r opts x) (test : simpleTree x = true) (path : List Nat) :
    ∃ ts ρ us σ xs ps, x = .production .BlockStatement ts ρ [.production .Block us σ xs] ∧
      Normal (.production .Block us σ xs) ps ∧ Closed ps ∧
      LoopAudit.compile r opts x path (ModuleBody.cfg r) false =
        .ok (.body (result (legacy r (ModuleBody.cfg r)) ps)) := by
  obtain ⟨ts,ρ,_,leaf,shape⟩ := form (s := ⟨x,path,false⟩) origin tag
  change x = _ at leaf
  rw [leaf] at loc test supply ⊢
  have atBlock := (loc.child (.head _)).position
  cases shape with
  | empty =>
    exact ⟨_,_,_,_,_,[],rfl,Normal.empty,by simp [Closed],
      StatementAudit.Blocks.enclose (empty ok atBlock)⟩
  | @body list us σ left right items =>
    have inner : StatementAudit.Blocks.Each r opts (ModuleBody.cfg r) (ModuleBody.cfg r)
        list (1::0::path) := by
      intro z pos site d p
      have source := p.evidence (d.generated items)
      have pass := StatementAudit.Blocks.checkedItem (blockTest test) d p
      have sub := (direct d).trans (focused p)
      have nested : Within (.production .BlockStatement ts ρ
          [.production .Block us σ [.terminal left,list,.terminal right]]) list := ⟨[0,1],rfl⟩
      have here := nested.trans sub
      have below : Operands.Supply r opts site.tree := fun a atA => supply a (here.trans atA)
      obtain ⟨_,_,_,k,mem,sym⟩ := p.location
      rcases StatementAudit.Blocks.simple_kind pass sym mem with rfl|ordinary
      · obtain ⟨_,_,_,_,_,ps,eq,names,closed,run⟩ :=
          compileBlock ok (loc.trans here) source sym below pass site.path
        refine ⟨result (legacy r (ModuleBody.cfg r)) ps,?_,?_,closed.flags.1,closed.flags.2⟩
        · rw [p.not_tail rfl]; exact run
        cases p.immediatePath (by decide) eq
        exact StatementAudit.Blocks.innerNames names
      · exact ordinaryPart ok (loc.trans here) below p source sym ordinary
    obtain ⟨_,ord⟩ := StatementAudit.order items (1::0::path) false
    obtain ⟨ps,done,names,closed⟩ := StatementAudit.Blocks.assemble ord inner
    exact ⟨_,_,_,_,_,ps,rfl,names.enclose ord,closed,
      StatementAudit.Blocks.enclose (body ok atBlock (names.enclose ord) done)⟩
termination_by sizeOf x
decreasing_by
  have size := sub.le
  rw [leaf]
  simp
  omega


/-- Ordinary module items consisting of a block, including nested
blocks, variable declarations, lexical and resource bindings, expression,
throw, empty and debugger statements. -/
def includes (check : Node → Bool) : Node → Bool
  | .production .StatementListItem _ _ [.production .Statement _ _
      [x@(.production .BlockStatement ..)]] => simpleTree x && check x
  | _ => false

def supported := includes Operands.covers

theorem block_body (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n x) (origin : Origin (ModuleBody.cfg r) x)
    (tag : x.symbol = some .BlockStatement)
    (supply : Operands.Supply r opts x) (test : simpleTree x = true) :
    Bindings.Body r opts x := by
  intro path
  obtain ⟨_,_,_,_,_,_,_,_,closed,code⟩ := compileBlock ok loc origin tag supply test path
  exact ⟨_,code,closed.flags⟩

theorem item_body_if (check : Node → Bool) (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n x)
    (source : StatementAudit.Chain (ModuleBody.cfg r) (Origin (ModuleBody.cfg r)) .StatementListItem x)
    (give : ∀ y, Within n y → check y = true → Operands.Supply r opts y)
    (test : includes check x = true) : Bindings.Body r opts x := by
  unfold includes at test
  split at test
  · cases source with
    | base => contradiction
    | wrap _ _ statement =>
      cases statement with
      | base => contradiction
      | wrap _ _ block =>
        cases block with
        | wrap impossible => contradiction
        | base _ origin =>
          obtain ⟨shape,clean⟩ := Bool.and_eq_true_iff.mp test
          have sub := ((loc.child (.head _)).position.child (.head _)).position
          exact ((block_body ok sub origin rfl (give _ sub clean) shape).wrap
            (by decide)).wrap (by decide)
  · contradiction

theorem item_body (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n x)
    (source : StatementAudit.Chain (ModuleBody.cfg r) (Origin (ModuleBody.cfg r)) .StatementListItem x)
    (test : supported x = true) : Bindings.Body r opts x :=
  item_body_if Operands.covers ok loc source (fun _ => Operands.supply_at ok) test

theorem ready_if (check : Node → Bool) (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a',i) ∈ articles.zipIdx)
    (give : ∀ y, Within n y → check y = true → Operands.Supply r opts y)
    (test : includes check a'.node = true) : Ready r opts i a' := by
  obtain ⟨⟨_,item⟩,position⟩ := Expressions.at_item doc member
  cases item with
  | imported => contradiction
  | exported decl => cases decl <;> contradiction
  | ordinary =>
    have compiled := item_body_if check ok ⟨_,position⟩ (Simple.ordinary ok doc member) give test
    exact ⟨⟨_,_,_,rfl⟩,compiled.statement ok ⟨_,position⟩ rfl⟩

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a',i) ∈ articles.zipIdx)
    (test : supported a'.node = true) : Ready r opts i a' :=
  ready_if Operands.covers ok doc member (fun _ => Operands.supply_at ok) test

/-- A single expression coverage pass suffices across all module items. -/
theorem ready_with (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a',i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n)
    (test : includes (fun _ => true) a'.node = true) : Ready r opts i a' :=
  ready_if _ ok doc member (fun _ loc _ _ sub => supply _ (loc.trans sub)) test

end Ecma262.Runtime.ModuleCoverage.Blocks
