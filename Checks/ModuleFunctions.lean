import Ecma262.Runtime.ModuleCoverage.Functions
import Checks.ModuleExpressionSupport
import Checks.HoistableReturns

namespace Checks.ModuleFunctions
open Ecma262 Grammar Runtime ScriptSyntax SourceCode StatementAudit
open Checks.ModuleSyntax (cfg kwExport kwDefault)
open Checks.ModuleExpressionSupport (letter)
open Checks.ClassSyntax (binding className semi)
open Checks.Generators (asyncTok fn star lp rp lb rb)
open Checks.HoistableReturns (ret statements)
open Checks.PatternAudit (spacedThis)

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

/-- Exercise a strict module and a return expression in the inner
function. All yield and await arguments come from the actual production. -/
def code (ρ : Env) (args : List Argument) :
    Derivation cfg (productions cfg) ρ [.call .FunctionStatementList args]
      (statements true ++ [rb]) [rb] := by
  prefixRule (statements true) leaving [rb]
  refine .take ?_
  iterate 2 prefixRule (statements true) leaving [rb]
  refine Derivation.call (part := statements true) (ts := [rb])
    (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) ?_ ?_ rfl .done
  · intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl
  refine Derivation.call (part := [ret,spacedThis,semi]) (ts := [rb])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word (t := ret) rfl (.noLT rfl ?_)
  refine Derivation.call (part := [spacedThis]) (ts := [semi,rb])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 20 prefixRule [spacedThis] leaving [semi,rb]
  exact .word (t := spacedThis) rfl .done

def bind {ρ args rest out body} (next : Derivation cfg (productions cfg) ρ body rest out) :
    Derivation cfg (productions cfg) ρ (.call .BindingIdentifier args :: body) ([binding] ++ rest) out := by
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := binding) ?_ .done) rfl .done
  exact letter 67 rfl .done

def asyncToken : Token := {asyncTok with leading := [32]}

def tokens (a g named : Bool) : Grammar.Stream :=
  (if a then [asyncToken] else []) ++ [fn] ++ (if g then [star] else []) ++
    (if named then [binding] else []) ++ [lp,rp,lb] ++ statements true ++ [rb]

def function (a g named : Bool) (ρ : Env) (args : List Argument)
    (allowed : named = false → bindArgs cfg ρ args .Default = true) :
    Derivation cfg (productions cfg) ρ [.call (Hoistable.goal a g) args] ((tokens a g named) ++ []) [] := by
  cases a <;> cases g <;> cases named
  all_goals
    first
    | refine Derivation.call (part := tokens _ _ true) (ts := []) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
    | refine Derivation.call (part := tokens _ _ false) (ts := []) (r := ⟨[(.Default,true)],_,.always⟩)
        (.tail _ (.head _)) ?_ ?_ rfl .done
      · intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; exact allowed rfl
    try refine .word (t := asyncToken) rfl (.noLT rfl ?_)
    refine .word (t := fn) rfl ?_
    try refine .word (t := star) rfl ?_
    try refine bind (rest := [lp,rp,lb] ++ statements true ++ [rb]) ?_
    refine .word (t := lp) rfl ?_
    refine Derivation.call (part := []) (ts := [rp,lb] ++ statements true ++ [rb])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
    refine Derivation.call (part := statements true) (ts := [rb])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
    first | exact code _ _ | (prefixRule (statements true) leaving [rb]; exact code _ _)

def hoist (a g named : Bool) (ρ : Env) (args : List Argument)
    (allowed : named = false → bindArgs cfg ρ args .Default = true) :
    Derivation cfg (productions cfg) ρ [.call .HoistableDeclaration args] ((tokens a g named) ++ []) [] := by
  refine Derivation.call (part := tokens a g named) (ts := [])
    (r := ⟨[],[.call (Hoistable.goal a g) [.pass .Yield,.pass .Await,.pass .Default]],.always⟩)
    ?_ (by simp) ?_ rfl .done
  · cases a <;> cases g <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail
  exact function a g named (bindArgs cfg ρ args) [.pass .Yield,.pass .Await,.pass .Default] allowed

def declaration (a g : Bool) (ρ : Env) (args : List Argument) :
    Derivation cfg (productions cfg) ρ [.call .Declaration args] ((tokens a g true) ++ []) [] := by
  firstRule (tokens a g true)
  refine hoist a g true _ _ ?_
  intro h; contradiction

inductive Position where
  | ordinary | direct | defaultNamed | defaultAnonymous

def Position.named : Position → Bool
  | .defaultAnonymous => false
  | _ => true

def Position.header : Position → Grammar.Stream
  | .ordinary => []
  | .direct => [kwExport]
  | .defaultNamed | .defaultAnonymous => [kwExport,kwDefault]

def stream (pos : Position) (a g : Bool) := pos.header ++ tokens a g pos.named

def defaultExport (a g named : Bool) (ρ : Env) :
    Derivation cfg (productions cfg) ρ [.call .ExportDeclaration []]
      (([kwExport,kwDefault] ++ tokens a g named) ++ []) [] := by
  refine Derivation.call (part := [kwExport,kwDefault] ++ tokens a g named) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (by simp) (.word (t := kwExport) rfl (.word (t := kwDefault) rfl ?_)) rfl .done
  refine hoist a g named _ _ ?_
  intro; rfl

def item (pos : Position) (a g : Bool) (ρ : Env) :
    Derivation cfg (productions cfg) ρ [.call .ModuleItem []] ((stream pos a g) ++ []) [] := by
  cases pos
  · refine Derivation.call (part := tokens a g true) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    refine Derivation.call (part := tokens a g true) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    exact declaration a g _ _
  all_goals
    refine Derivation.call (part := stream _ a g) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
  · refine Derivation.call (part := stream .direct a g) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) (.word (t := kwExport) rfl
      (.look ?_ ?_)) rfl .done
    · cases a <;> cases g <;> rfl
    exact declaration a g _ _
  · exact defaultExport _ _ true _
  · exact defaultExport _ _ false _

def parsed (pos : Position) (a g : Bool) : Parse cfg .Module [] (stream pos a g) := by
  unfold Parse
  rw [← List.append_nil (stream pos a g)]
  firstRule (stream pos a g)
  refine .take ?_
  iterate 2
    firstRule (stream pos a g)
  exact item pos a g _

def subject (pos : Position) (a g : Bool) := root (parsed pos a g)

def Position.localName (pos : Position) := if pos.named then className else syntheticDefault

def Position.entries : Position → Grammar.ModuleSyntax
  | .ordinary => {}
  | .direct => {exports := [.localBinding className className],exportedBindings := [className]}
  | pos => ExportAudit.defaultSyntax pos.localName

theorem classified (pos : Position) (a g : Bool) :
    (ModuleBody.items (subject pos a g)).all ModuleCoverage.Functions.supported = true ∧
    SourceCode.check .module {} (subject pos a g) = .ok () ∧
    moduleSyntax (subject pos a g) = .ok pos.entries := by
  cases pos <;> cases a <;> cases g <;> exact ⟨rfl,rfl,rfl⟩

/-- A named default function contributes two static names, but exactly
one function declaration reaches the environment. An anonymous default
uses *default* there. No form contributes a var binding. -/
theorem compiled (r : Realm) (pos : Position) (a g : Bool) :
    ∃ create run, ModuleBody.compile r (subject pos a g) =
      .ok ⟨pos.entries,[.function pos.localName create],[],run⟩ := by
  cases pos <;> cases a <;> cases g <;> exact ⟨_,_,rfl⟩

theorem checked_support (r : Realm) (pos : Position) (a g : Bool) {src : Source}
    (text : ASI.RefinedText cfg .Module [] src (subject pos a g)) :
    ModuleCoverage.localSupport {r with browser := false} {} (subject pos a g) := by
  have ok : Accepted .module {} src (subject pos a g) := by
    refine ⟨text,(classified pos a g).2.1,?_,SourceSuccess.pattern_coverage ?_⟩
    · cases pos <;> cases a <;> cases g <;> rfl
    intro lit h
    cases pos <;> cases a <;> cases g <;> change lit ∈ ([] : List Node) at h <;> cases h
  intro articles doc article i member
  have mem : article ∈ articles := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact ModuleCoverage.Functions.ready (src := src) ok doc member
    (List.all_eq_true.mp (classified pos a g).1 _ (doc.items.symm ▸ List.mem_map_of_mem mem))

end Checks.ModuleFunctions
