module

public import Ecma262.Runtime.StatementAudit.BodyCompiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Bodies
open Grammar ScriptSyntax LoopAudit SourceCode Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg : Config} {k : NT} {ρ : Env}
  {ts : Grammar.Stream} {xs : List Node} {n y : Node} {s : Site} {part : ScriptBody}

def StatementReady (r : Realm) (opts : Options) (cfg : Config) (k : NT)
    (body : Node) (path : List Nat) :=
  ∃ part sc, compile r opts body path cfg false = .ok (.body part) ∧
    scopes body = .ok sc ∧ namesOf sc.normal.variables = .ok (part.variables.flatMap IR.VarDecl.names) ∧
    (k = .WithStatement → part.freeBreak = false ∧ part.freeContinue = false)

def Ready (r : Realm) (opts : Options) (n _y : Node) (s : Site) (k : NT) :=
  let cfg := config r (base r) n
  ∀ i child, s.tree.children[i]? = some child → Called (base r) child →
    AnnexC.occurrence n (i::s.path).reverse = some child →
    (child.symbol = some .Expression →
      ∃ e, compile r opts child (i::s.path) cfg false = .ok (.expr e)) ∧
    (child.symbol = some .Statement → StatementReady r opts cfg k child (i::s.path))

theorem collect (req : Request r n y s k) (eq : s.tree = .production k ts ρ xs)
    (layout : Layout (base r) k ρ xs) (ready : Ready r opts n y s k)
    (i : Nat) {j : NT} {us : Grammar.Stream} {σ : Env} {ys : List Node}
    (pos : xs[i]? = some (.production j us σ ys)) :
    let child := Node.production j us σ ys
    let cfg := config r (base r) n
    (child.symbol = some .Expression →
      ∃ e, compile r opts child (i::s.path) cfg false = .ok (.expr e)) ∧
    (child.symbol = some .Statement → StatementReady r opts cfg k child (i::s.path)) := by
  have here : s.tree.children[i]? = some (.production j us σ ys) := by rw [eq]; exact pos
  apply ready i _ here (layout.calls _ (List.mem_of_getElem? pos) _ _ _ _ rfl)
  rw [List.reverse_cons]
  exact occurrence_child req.occurrence here

private theorem finish (req : Request r n y s k) (kind : k ∈ kinds)
    (declared : namesOnly s.tree vars) (compiled :
      compile r opts s.tree s.path (config r (base r) n) false = .ok (.body (lowered k test part)))
    (names : namesOf vars = .ok (part.variables.flatMap IR.VarDecl.names))
    (closed : k = .WithStatement → part.freeBreak = false ∧ part.freeContinue = false) :
    Local r opts (config r (base r) n) y s := by
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl
  · exact req.of_vars (by decide) declared _ compiled names rfl rfl rfl rfl
  · exact req.of_vars (by decide) declared _ compiled names rfl (closed rfl).1 (closed rfl).2 rfl
  · exact req.of_vars (by decide) declared _ compiled names rfl rfl rfl rfl

theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds) (ready : Ready r opts n y s k) :
    Local r opts (config r (base r) n) y s := by
  obtain ⟨ts,ρ,xs,eq⟩ := req.production
  have layout := req.layout (by rintro rfl; contradiction) eq
  have valid := req.checked ok (by rintro rfl; contradiction)
  rw [eq] at valid
  cases form kind layout with
  | pre which =>
    obtain ⟨test,e⟩ := (collect req eq layout ready 2 rfl).1 rfl
    obtain ⟨part,sc,b,vars,names,closed⟩ := (collect req eq layout ready 4 rfl).2 rfl
    apply finish req kind (vars := sc.normal.variables) (test := test) (part := part) _ _ names closed
    · rw [eq]
      rcases which with rfl|rfl
      all_goals
        change (do return Scopes.same {variables := (← scopes _).normal.variables} :
          Declarations.Result) = _
        rw [vars];rfl
    · rw [eq]; exact compile_pre which valid e b
  | post =>
    obtain ⟨test,e⟩ := (collect req eq layout ready 4 rfl).1 rfl
    obtain ⟨part,sc,b,vars,names,closed⟩ := (collect req eq layout ready 1 rfl).2 rfl
    apply finish req kind (vars := sc.normal.variables) (test := test) (part := part) _ _ names closed
    · rw [eq]
      change (do return Scopes.same {variables := (← scopes _).normal.variables} :
        Declarations.Result) = _
      rw [vars];rfl
    · rw [eq]; exact compile_post valid e b

end Ecma262.Runtime.StatementAudit.Bodies
