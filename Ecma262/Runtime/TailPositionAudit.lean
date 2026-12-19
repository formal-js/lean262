module

public import Ecma262.Runtime.TailPositionAuditEmission
public import Ecma262.Runtime.ArrowAudit.Compiler
public import Ecma262.Runtime.FunctionDefinitionAudit.Compiler
public import Ecma262.Runtime.GeneratorDefinitionAudit.Compiler
public import Ecma262.Runtime.MethodDefinitionAudit.Strict
public import Ecma262.Runtime.ClassAudit.Closure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TailPositionAudit
open Grammar StrictMode Tail ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {x y root : Node} {i : Nat} {xs : List Node} {nt : NT} {ts : Grammar.Stream} {ρ : Env}
    {path route : List Nat} {origin : StrictOrigin} {s : Cursor}
    {r : Realm} {cfg : Config} {opts : ScriptSyntax.Options} {site : List Nat}

theorem visit_from_occurrence (found : AnnexC.occurrence root path = some x) :
    ∃ s, visit origin root path = some (x,s) := by
  suffices ∀ z, ∃ s, cursor z root path = some (x,s) from this _
  induction path generalizing root with
  | nil => cases found;exact fun z => ⟨z,rfl⟩
  | cons i path ih =>
    cases eq : root.children[i]? with
    | none => simp [AnnexC.occurrence,eq] at found
    | some y =>
      simp only [AnnexC.occurrence,eq,Bind.bind,Option.bind] at found
      intro z
      simp only [cursor,eq,Bind.bind,Option.bind]
      exact ih found _

theorem visit_append (seen : visit origin root path = some (x,s))
    (route : List Nat) :
    visit origin root (path ++ route) = cursor s x route := by
  unfold visit at *
  rw [cursor_append,seen]
  rfl

/-- Re-entering a syntax body after closure creation preserves the flags
for every internal address, even when the surrounding function differs. -/
theorem restart {body : Node} {strict : Bool}
    (seen : visit origin root path = some (x,s))
    (entry : cursor s x route = some (body,start strict body)) (inside : List Nat) :
    visit origin root (path ++ route ++ inside) = cursor (start strict body) body inside :=
  visit_append ((visit_append seen route).trans entry) inside

private theorem different {a b : NT} (ne : a ≠ b) : (a == b) = false := beq_eq_false_iff_ne.mpr ne

namespace Functions
open FunctionDefinitionAudit

def index {k : FunctionDefinitionAudit.Kind} (d : Definition k) :=
  (if k.async then 1 else 0) + d.id.toList.length + 5

/-- Both named and anonymous declarations and expressions. The index
counts the optional async keyword and binding, including default exports. -/
theorem body {k : FunctionDefinitionAudit.Kind} (d : Definition k) (cfg : Config) (pending flag : Bool) :
    cursor ⟨cfg.strict,pending,flag⟩ d.node [index d] =
      some (d.body,start (d.inner cfg).strict d.body) := by
  rcases d with ⟨_,_,_,_,_|id,_,_,_,_,_,_⟩
  all_goals cases k
  all_goals
    simp [cursor,index,Definition.node,Definition.children,Definition.inner,Definition.body,
      Definition.params,FunctionDefinitionAudit.Kind.async,FunctionDefinitionAudit.Kind.code,
      FunctionDefinitionAudit.Kind.goal,ParameterAudit.Frame.node,Node.children,descend,
      start,mode,childStrict,entersStrictFunction,functionCode,Contains.ordinaryOrGenerator,
      pendingArrow,bodySite,wrapped,Node.symbol,isBody,carries,Tail.child,functionRoot]
    simp (disch := decide) [different,Bool.or_comm]

/-- The request sent by the compiler to the function body and every
source address within it use that same fresh cursor, including default
exports whose omitted identifiers shift the address. -/
theorem compiled {k : FunctionDefinitionAudit.Kind} {d : Definition k}
    {name : Option JSString} (binding : d.binding cfg = .ok name)
    (seen : visit origin root path = some (d.node,s)) (strict : cfg.strict = s.inherited) :
    let inner := start (d.inner cfg).strict d.body
    compile r opts d.node site cfg s.tail =
      d.validate cfg site name
        (LoopAudit.compile r opts d.params (0::site) (d.inner cfg) false)
        (LoopAudit.compile r opts d.body (1::site) (d.inner cfg) inner.tail) ∧
    ∀ inside, visit origin root (path ++ [index d] ++ inside) = cursor inner d.body inside := by
  refine ⟨?_,?_⟩
  · unfold LoopAudit.compile
    rw [FunctionDefinitionAudit.compile,binding]
    exact piece_eq d r opts cfg site name
  · apply restart seen
    have h := body d cfg s.pending s.tail
    rw [strict] at h
    exact h

end Functions

namespace Arrows
open ArrowAudit

variable {node head params body : Node}

theorem boundary (shape : Shape nt node head params body) (cfg : Config) (pending flag : Bool) :
    cursor ⟨cfg.strict,pending,flag⟩ node [node.children.length-1] =
      some (body,start (inner cfg body).strict body) := by
  have form := shape.bodyForm
  cases shape <;> cases form
  all_goals
    simp [cursor,inner,ParameterAudit.Frame.node,Node.children,descend,start,mode,
      childStrict,entersStrictFunction,functionCode,Contains.ordinaryOrGenerator,
      pendingArrow,bodySite,wrapped,Node.symbol,isBody,carries,Tail.child,functionRoot,bodyGoal]
    simp (disch := decide) [different,Bool.or_comm]

theorem compiled (shape : Shape nt node head params body)
    (seen : visit origin root path = some (node,s)) (strict : cfg.strict = s.inherited) :
    let state := start (inner cfg body).strict body
    compile r opts node site cfg s.tail =
      steps cfg site nt node head params body
        (compile r opts head (0::site) (inner cfg body) false)
        (compile r opts body (1::site) (inner cfg body) state.tail) ∧
    ∀ inside, visit origin root (path ++ [node.children.length-1] ++ inside) =
      cursor state body inside := by
  refine ⟨?_,?_⟩
  · unfold compile
    rw [shape.fold,shape.piece];rfl
  · apply restart seen
    have h := boundary shape cfg s.pending s.tail
    rw [strict] at h
    exact h

/-- The inner FunctionBody of a braced arrow is a second syntactic
body boundary. The ordinary child traversal uses exactly the flag that
restarting at that boundary requests. An async wrapper remains disabled. -/
theorem concise_edge {async : Bool} (form : Body async body) (strict : Bool)
    (hit : body.children[i]? = some y) :
    descend (start strict body) body i y =
      ⟨strict,false,(start strict body).tail && carries body i⟩ := by
  cases form <;> rcases i with _|⟨_|⟨_|i⟩⟩
  all_goals simp [Node.children] at hit
  all_goals subst y; cases async <;> cases strict <;> rfl

theorem concise_visit {async strict : Bool} (form : Body async body)
    (seen : visit origin root path = some (body,start strict body))
    (hit : body.children[i]? = some y) (inside : List Nat) :
    visit origin root (path ++ [i] ++ inside) =
      cursor ⟨strict,false,(start strict body).tail && carries body i⟩ y inside := by
  have h := child_visit seen hit
  rw [concise_edge form strict hit] at h
  exact visit_append h inside

end Arrows
namespace Methods
open MethodDefinitionAudit

variable {k : MethodDefinitionAudit.Kind} {node core : Node} {p : MethodDefinitionAudit.Parts}

/-- Includes getters, setters and all three async/generator wrappers.
The path counts the dispatch wrapper only for wrapped methods. -/
theorem boundary (shape : Definition k node core p) (cfg : Config) (pending flag : Bool) :
    cursor ⟨cfg.strict,pending,flag⟩ node (k.path k.codeIndex) =
      some (p.code k,start (p.inner cfg k).strict (p.code k)) := by
  cases shape <;> rename_i nesting layout <;> cases layout <;> first | contradiction | skip
  all_goals
    simp [cursor,Parts.inner,Parts.code,MethodDefinitionAudit.Kind.path,
      MethodDefinitionAudit.Kind.nested,MethodDefinitionAudit.Kind.codeIndex,
      MethodDefinitionAudit.Kind.bodyTag,ParameterAudit.Frame.node,Node.children,descend,
      start,mode,childStrict,entersStrictFunction,functionCode,Contains.ordinaryOrGenerator,
      pendingArrow,bodySite,wrapped,Node.symbol,isBody,carries,Tail.child,functionRoot]
    simp (disch := decide) [different,Bool.or_comm]

theorem compiled {name : IR.MethodKey} {ps : List Parameter} {program : ScriptBody}
    (shape : Definition k node core p)
    (seen : visit origin root path = some (node,s)) (strict : cfg.strict = s.inherited)
    (inputs : Children r opts cfg site k p name ps program) :
    let state := start (p.inner cfg k).strict (p.code k)
    compile r opts node site cfg s.tail = output cfg site k core p name ps program ∧
    compile r opts (p.code k) (1::site) (p.inner cfg k) state.tail = .ok (.body program) ∧
    ∀ inside, visit origin root (path ++ k.path k.codeIndex ++ inside) =
      cursor state (p.code k) inside := by
  refine ⟨shape.translate inputs,inputs.body,?_⟩
  apply restart seen
  have h := boundary shape cfg s.pending s.tail
  rw [strict] at h
  exact h

end Methods

namespace Generators
open GeneratorDefinitionAudit

variable {k : GeneratorDefinitionAudit.Kind} {node : Node} {p : GeneratorDefinitionAudit.Parts}

private theorem directive (layout : Layout k node p) :
    entersStrictFunction node p.body = hasUseStrictDirective p.body := by
  have code : p.body.symbol = some k.body := by cases layout <;> assumption
  unfold entersStrictFunction
  rw [layout.tag.2,code]
  change (_ && node.children.any _) = _
  rw [Ecma262.Grammar.StrictMode.any_filter_symbol,layout.nodes]
  cases layout with
  | named _ id ps result | unnamed _ ps result =>
    rcases k with ⟨_|_,_|_⟩
    all_goals
      simp [*,functionCode,GeneratorDefinitionAudit.Kind.body,GeneratorDefinitionAudit.Kind.goal,
        Contains.ordinaryOrGenerator,isBody]

theorem boundary (layout : Layout k node p) (cfg : Config) (pending flag : Bool) :
    ∃ i, cursor ⟨cfg.strict,pending,flag⟩ node [i] =
      some (p.body,start (p.inner cfg).strict p.body) := by
  have tag : p.body.symbol = some k.body := by cases layout <;> assumption
  have mem : p.body ∈ node.children := by
    apply (List.mem_filter (p := fun n : Node => n.symbol.isSome)).mp _ |>.1
    rw [layout.nodes];simp
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨i,?_⟩
  simp only [cursor,hit,Bind.bind,Option.bind,descend,childStrict,directive layout]
  rw [show mode cfg.strict node = cfg.strict by
    rw [mode,layout.tag.2]
    rcases k with ⟨_|_,_|_⟩ <;> cases cfg.strict <;> rfl]
  have off : carries node i = false := by
    rw [carries,layout.tag.2]
    rcases k with ⟨_|_,_|_⟩ <;>
      simp [GeneratorDefinitionAudit.Kind.goal,Tail.child] <;> split <;> rfl
  simp only [off,Bool.and_false,pendingArrow,bodySite,tag,start,functionRoot,Parts.inner]
  rw [layout.tag.2]
  rcases k with ⟨_|_,_|_⟩ <;>
    simp (disch := decide) [Bool.or_comm,GeneratorDefinitionAudit.Kind.goal,GeneratorDefinitionAudit.Kind.body,
      different]

theorem compiled {ps : List Parameter} {program : ScriptBody}
    (layout : Layout k node p) (seen : visit origin root path = some (node,s))
    (strict : cfg.strict = s.inherited) (inputs : Child r opts cfg site p ps program) :
    compile r opts node site cfg s.tail =
      (check cfg node p program).map (fun _ => result k (p.syntaxTree k cfg node site) p.name) ∧
    ∃ i, ∀ inside, visit origin root (path ++ [i] ++ inside) =
      cursor ⟨(p.inner cfg).strict,false,false⟩ p.body inside := by
  obtain ⟨i,atBody⟩ := boundary layout cfg s.pending s.tail
  rw [strict] at atBody
  refine ⟨layout.compile inputs,i,?_⟩
  have tag : p.body.symbol = some k.body := by cases layout <;> assumption
  have off : functionRoot (p.inner cfg).strict p.body = false := by
    rw [functionRoot,tag]
    rcases k with ⟨_|_,_⟩ <;> cases (p.inner cfg).strict <;> rfl
  have finish := restart seen atBody
  rw [start,off] at finish
  exact finish

end Generators

namespace Classes

/-- Entering a class activates strictness, but this is no function-body
entrance. It cannot forward a tail bit from an enclosing expression. -/
theorem enter (classKind : nt = .ClassDeclaration ∨ nt = .ClassExpression)
    (inside : (.production nt ts ρ xs : Node).children[i]? = some y)
    (child : y.symbol = some .ClassTail) :
    cursor s (.production nt ts ρ xs) [i] = some (y,⟨true,false,false⟩) := by
  simp only [cursor,inside,Bind.bind,Option.bind,descend,mode,bodySite,carries,pendingArrow,child]
  rcases classKind with rfl|rfl <;>
    simp [Node.symbol,Node.children,Tail.child] <;> split <;> intro <;> rfl

/-- Re-entry of a synthetic strict function from ClassStaticBlock does
not make a call a tail call. Nested functions still restart normally. -/
theorem staticBlock {code : Node} {a b z : Grammar.Stream}
    (tag : code.symbol = some .ClassStaticBlockBody) (strict : s.inherited = true)
    (seen : visit origin root path = some
      (.production .ClassStaticBlock ts ρ [.terminal a,.terminal b,code,.terminal z],s))
    (ready : runtimeCoversReady code = true) (flags : SourceFlags)
    (ctx : ExecutionContext) (env : EnvId) (stack : ContextStack) :
    let slots := ClassAudit.synthetic code site flags ctx env stack
    translateBody r (slots.config r) opts slots.code (1::site) =
      compile r opts code (1::site) (slots.config r) false ∧
    ∀ inside, visit origin root (path ++ [2] ++ inside) =
      cursor ⟨true,false,false⟩ code inside := by
  intro slots
  constructor
  · change translateBody r (slots.config r) opts code (1::site) = _
    rw [translateBody,ready,functionRoot,tag]
    rfl
  · have eq := child_visit (i := 2) (y := code) seen rfl
    simp only [descend,strict,mode,Bool.true_or,ite_true,bodySite,tag] at eq
    have root : visit origin root (path ++ [2]) = some (code,⟨true,false,false⟩) := by
      rw [eq]
      simp [carries,Tail.child,Node.symbol,Node.children]
    exact visit_append root

end Classes

end Ecma262.Runtime.TailPositionAudit
