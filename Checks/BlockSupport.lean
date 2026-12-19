import Ecma262.Runtime.StatementAudit.BlocksNested
import Ecma262.Runtime.SourceDecision.Blocks.Accepted
import Ecma262.Grammar.BlockText
import Checks.Refinement

namespace Checks.BlockSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar SourceCode ScriptSyntax StatementAudit

variable {r : Realm} {opts : Options} {s : Site} {n y : Node}

theorem empty (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .BlockStatement)
    (eq : s.tree = .production .BlockStatement ts ρ
      [.production .Block us σ [.terminal a,.terminal b]]) :
    Local r opts (config r (base r) n) y s := by
  apply Blocks.local_of_ready ok req rfl
  intro _ _ _ _ _ _ _ _ shape
  rw [eq] at shape
  cases shape

/-- A block containing only empty and debugger statements leaves no
semantic translation condition on individual children. -/
theorem basic (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .BlockStatement)
    (simple : ∀ ts ρ us σ a b x, s.tree = Blocks.nested ts ρ us σ a b x →
      ∀ z pos site, Direct x (1::0::s.path) z pos →
        Focus (base r) .StatementListItem z pos false site →
        site.tree.symbol = some .EmptyStatement ∨ site.tree.symbol = some .DebuggerStatement) :
    Local r opts (config r (base r) n) y s := by
  apply Blocks.local_of_ready ok req rfl
  intro _ _ _ _ _ _ _ _ nested _ _ _ d p origin _ _
  obtain ⟨_,_,_,k,_,tag⟩ := p.location
  have h := simple _ _ _ _ _ _ _ nested _ _ _ d p
  rw [tag] at h
  simp only [Option.some.injEq] at h
  have good : k ∈ simpleKinds := by rcases h with rfl|rfl <;> decide
  apply Blocks.simple p origin tag good
  obtain ⟨_,_,_,eq⟩ := p.actual tag
  rw [eq] at origin ⊢
  exact (origin.simple good).vacuous h

/-- Changing the enclosing scope changes the declaration list for
a function. The ordinary variable stays visible outside the block. -/
theorem hoistable (name other : JSString) (make : IR.FunctionDecl) (run : IR.Stmt) :
    let parts : List ScriptBody :=
      [{code := run,variables := [.function name make]},{code := run,variables := [.binding [other]]}]
    StatementAudit.lexical parts = [] ∧ StatementAudit.variables parts = [name,other] ∧
      Blocks.lex parts = [name] ∧ Blocks.vars parts = [other] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem disposal (run : IR.Stmt) (web : Bool) :
    let inner : ScriptBody := {code := run,usingDecl := true}
    (ScriptBody.list [inner]).usingDecl = true ∧
      (Blocks.result web [inner]).usingDecl = false := by
  exact ⟨rfl,rfl⟩


set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Grammar.ASI

def program : Source := [123,123,59,125,125]

def derivation (c : Config) : Parse c .Script [] (input program) := by
  refine Derivation.call (part := input program) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 5 refine Derivation.call (part := input program) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input program) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [123,59,125]) (ts := input [125]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 3 refine Derivation.call (part := input [123,59,125]) (ts := input [125]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [123,59,125]) (ts := input [125]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [59]) (ts := input [125,125]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := input [59]) (ts := input [125,125]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [59]) (ts := input [125,125]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [59]) (ts := input [125,125]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl .done) rfl .done

def parsed (c : Config) := restoreSpans (List.replicate program.length false) (root (derivation c))

theorem source (c : Config) : RefinedText c .Script [] program (parsed c) := by
  have h : BlockText.Balanced program := .block .nil (.block .nil (.semi .nil))
  obtain ⟨_,lexed⟩ := BlockText.lexed c (goal := .Script) rfl rfl
    (before := []) (by simp [BlockText.Clean]) true h.marks (fun _ => h.initial)
  exact .parsed lexed (derivation c)
    (BlockText.copied c .Script [] program _ (by simpa [input] using roles_count (derivation c) .other))
    ⟨.unchanged,rfl⟩

theorem nested_storage {h : Heap} {id : Nat} (r : Realm) (opts : Options) (δ : Dispatch) (host : Option Nat)
    (free : h.scripts id = none) :
    ∃ h', Runs δ h (parseScript r (.points program) host opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨r,parsed (base r),host⟩ := by
  have ok : Accepted .script (sourceFeatures r opts) program (parsed (base r)) := by
    apply (SourceDecision.Blocks.accept_parse r _ .script (.inl rfl)).mpr
    · exact source (base r)
    · unfold SourceAgreement.Blocks.Within program
      intro p mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  exact Blocks.stored ok rfl free δ host

theorem inserted_debugger {h : Heap} {id : Nat} (r : Realm) (web : r.browser = false)
    (δ : Dispatch) (host : Option Nat) (free : h.scripts id = none) :
    ∃ h', Runs δ h (parseScript r (.points Checks.ASI.debuggerToken.text) host {}) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨r,restoreSpans [false,true] (root Checks.ASI.SourceCheck.script),host⟩ := by
  have parsed : RefinedText (base r) .Script [] Checks.ASI.debuggerToken.text
      (restoreSpans [false,true] (root Checks.ASI.SourceCheck.script)) := by
    unfold base
    rw [web]
    exact Checks.Refinement.source_refined
  have ok : Accepted .script (sourceFeatures r {}) _ _ := SourceSuccess.accepted parsed rfl
    (SourceSuccess.pattern_coverage (by intro lit m; cases m))
  exact Blocks.stored ok rfl free δ host

def check (s : String) : Option Bool :=
  let src : Source := s.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩
  match SourceDecision.totalAccepted .script {} src with
  | .yes t _ => some (Blocks.onlyBasic t)
  | .no _ => none

#guard check "{{debugger;};debugger}" == some true
#guard check "{{debugger;}x;}" == some false

end Checks.BlockSupport
