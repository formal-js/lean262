import Ecma262.Grammar.BlockText
import Ecma262.Runtime.ModuleCoverage.Blocks
import Ecma262.Runtime.SourceTest
import Checks.ModuleSimple
import Checks.BlocksCore

namespace Checks.ModuleBlocks
open Ecma262 Grammar Runtime ModuleCoverage SourceCode Grammar.ASI ScriptSyntax
open Checks.ModuleSyntax (cfg)
open Checks.ModuleSimple (At asItem start more)

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

def blank : At .BlockStatement (input [123,125]) := by
  intro env args rest
  refine Derivation.call (part := input [123,125]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [123,125]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.skip (.word rfl .done))) rfl .done

def inside : At .BlockStatement (input [123,123,125,125]) := by
  intro env args rest
  refine Derivation.call (part := input [123,123,125,125]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [123,123,125,125]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [123,125]) (ts := ⟨[125],false,[]⟩ :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 2
    refine Derivation.call (part := input [123,125]) (ts := ⟨[125],false,[]⟩ :: rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact blank _ _ _

def source : Source := [123,125,123,123,125,125]

def parsed : Parse cfg .Module [] (input source) := by
  refine Derivation.call (part := input source) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := input source) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact more (start (asItem (.head _) blank)) (asItem (.head _) inside) _ []

theorem accepted : Accepted .module {} source (root parsed) := by
  have sync : BlockText.Balanced source := .block (.block .nil .nil) (.block .nil .nil)
  obtain ⟨_,lex⟩ := BlockText.lexed cfg (goal := .Module) rfl rfl (before := [])
    (by simp [BlockText.Clean]) true sync.marks (fun _ => sync.initial)
  have steps := BlockText.copied cfg .Module [] source (roles .other parsed) rfl
  have text : RefinedText cfg .Module [] source (root parsed) := by
    refine .parsed lex parsed steps (⟨.unchanged,rfl⟩ : FullyRefines _ (root parsed) (root parsed))
  refine ⟨text,rfl,rfl,Runtime.SourceSuccess.pattern_coverage ?_⟩
  intro lit h
  change lit ∈ ([] : List Node) at h
  contradiction

def covers (n : Node) := (ModuleBody.items n).all Blocks.supported

theorem support {r : Realm} {opts : Options}
    (ok : Accepted .module (sourceFeatures r opts) src n) (pass : covers n = true) :
    localSupport r opts n := by
  intro xs doc a i member
  have mem : a ∈ xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact Blocks.ready ok doc member (List.all_eq_true.mp pass _
    (doc.items.symm ▸ List.mem_map_of_mem mem))

theorem two_blocks (r : Realm) :
    let realm := {r with browser := false}
    let empty := StatementAudit.Blocks.result false []
    localSupport realm {} (root parsed) ∧
      ModuleBody.compile realm (root parsed) = .ok
        (ExportAudit.assembleCode realm {} [empty,StatementAudit.Blocks.result false [empty]]) := by
  intro realm empty
  exact ⟨support (r := realm) (opts := {}) accepted rfl,rfl⟩


/-- Top-level await is enabled by the module grammar. The async resource
is local to the block and its cleanup uses the module realm. -/
theorem async_resource (r : Realm) (path : List Nat) :
    let decl := DeclarationAudit.lexicalBody true .asyncResource [Checks.BindingsCore.thisEntry]
    let body := StatementAudit.Blocks.result false [decl]
    decl.run r = lexicalDeclaration r true (some (.asyncDispose (wrapDisposeMethod r)))
        ((bindingItems [Checks.BindingsCore.thisEntry]).map (·.denote r)) ∧ body.usingDecl = false ∧
    Runtime.LoopAudit.compile r {} Checks.BlocksCore.refinedBlock path (ModuleBody.cfg r) false =
      .ok (.body body) := by
  have eq : r = Checks.BlocksCore.setBrowser r r.browser := rfl
  rw [eq]
  generalize r.browser = b
  cases b <;> exact ⟨rfl,rfl,rfl⟩

def read (input : String) :=
  SourceTest.checkTree .module covers {} (input.toList.map fun c => ⟨c.val.toNat,by have := c.valid;omega⟩)

theorem source_result {r : Realm} {opts : Options} {src : Source}
    (yes : SourceTest.checkTree .module covers (sourceFeatures r opts) src = some true) :
    ∃ n code, Accepted .module (sourceFeatures r opts) src n ∧ ModuleBody.compile r n opts = .ok code := by
  obtain ⟨n,ok,pass⟩ := SourceTest.check_some.mp yes
  obtain ⟨code,translated⟩ := translation ok (support ok pass)
  exact ⟨n,code,ok,translated⟩

#guard read "{}{{}}" == some true
#guard read "{var a=1,a=2;{const a=3; a;}}" == some true
#guard read "{let a=1;{var a;}}" == none
#guard read "{using x=f();{await using y=g();}}" == some true
#guard read "{const [x,...r]=items; throw r;}" == some true
#guard read "{var x; with (x) {}}" == none
#guard read "{if (x) y();}" == some false

end Checks.ModuleBlocks
