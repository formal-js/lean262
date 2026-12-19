module

public import Ecma262.Runtime.ModuleCoverage.Expressions.Items

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Expressions
open Grammar SourceCode AnnexC ScriptSyntax ExportAudit ExpressionCoverage

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {r : Realm} {opts : Options} {n x y : Node} {src : Source}
    {xs : List Article} {a : Article} {i : Nat}

/-- A syntactic test on the module's own items. The accepted grammar
distinguishes default expressions from exported declarations. -/
def supported : Node → Bool
  | .production .ExportDeclaration _ _
      [.terminal _,.terminal _,rhs@(.production .AssignmentExpression ..),.terminal _] => core rhs
  | other => header other

def Covered (n : Node) := ∀ x ∈ ModuleBody.items n, supported x = true

theorem every (ok : Accepted .module (sourceFeatures r opts) src n)
    (covered : Covered n) : localSupport r opts n := by
  intro xs doc a i member
  have mem : a ∈ xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  have pass := covered _ (doc.items.symm ▸ List.mem_map_of_mem mem)
  obtain ⟨⟨_,item⟩,_⟩ := at_item doc member
  cases item with
  | imported => trivial
  | ordinary => contradiction
  | exported decl =>
    cases decl with
    | fromModule | withAttributes | localList => trivial
    | direct kind => rcases kind with rfl|rfl <;> contradiction
    | defaultDeclaration kind => rcases kind with rfl|rfl <;> contradiction
    | defaultExpression =>
      obtain ⟨_,e,code,_⟩ := default_item ok doc member pass
      exact ⟨e,code⟩

theorem compile (ok : Accepted .module (sourceFeatures r opts) src n) (covered : Covered n) :
    ∃ code, ModuleBody.compile r n opts = .ok code :=
  translation ok (every ok covered)

def Stored (δ : Dispatch) (r : Realm) (opts : Options) (src : Source) (n : Node)
    (h final : Heap) (id : ModuleId) (host : Option Nat) (code : ModuleBody.Code) : Prop :=
  moduleSyntax n = .ok code.entries ∧ ModuleBody.compile r n opts = .ok code ∧
  Runs δ h (parseSourceModule r (.points src) host opts) final (.ok (.ok id)) ∧
  final.modules id = some (SourceSuccess.record r host n code) ∧
  ∃ s, SourceRecord r src host opts (SourceSuccess.record r host n code) s ∧
    (SourceSuccess.record r host n code).view = .source (encode s) [] ∧
    ModuleResolution.sourceEntries (encode s) = some s

variable {h : Heap} {id : ModuleId}

theorem install (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n xs) (compiled : translateItems r opts xs = .ok bs)
    (good : ∀ b ∈ bs, Good b) (fresh : h.modules id = none)
    (δ : Dispatch) (host : Option Nat) :
    ∃ m final, Stored δ r opts src n h final id host (assembleCode r m bs) := by
  obtain ⟨m,stat,done⟩ := assemble ok doc compiled good
  obtain ⟨final,run,stored⟩ := SourceRejection.moduleStored (δ := δ) (host := host) ok done fresh
  obtain ⟨_,record,s,saved,rest⟩ := source_success run
  cases saved.symm.trans stored
  exact ⟨m,final,stat,done,run,stored,s,rest⟩

theorem store (ok : Accepted .module (sourceFeatures r opts) src n)
    (covered : Covered n) (fresh : h.modules id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ code final, Stored δ r opts src n h final id host code := by
  obtain ⟨xs,doc⟩ := module_text ok.parsed
  obtain ⟨bs,code,good⟩ := ordered (every ok covered _ doc)
  obtain ⟨_,final,saved⟩ := install ok doc code good fresh δ host
  exact ⟨_,final,saved⟩

end Ecma262.Runtime.ModuleCoverage.Expressions
