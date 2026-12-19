module

public import Ecma262.Runtime.DynamicAudit.Constructors
public import Ecma262.Runtime.GeneratorDefinitionAudit.Checks
public import Ecma262.Runtime.StrictMode.Traversal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicCoverage
open Grammar Grammar.SourceCode Grammar.StrictMode AnnexC GeneratorDefinitionAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {kind : DynamicKind} {texts : List JSString} {body : JSString}
    {src : DynamicSource kind texts body} {f : Features} {p b e : Node}

/-- A comparison with an alternative validation pass seeded by the
separately parsed body. Only the assembled expression's own mode is used
in the constructor. The final theorem characterizes which checks would
be added if that seed were changed. -/
def additionalCheck (body expr : Node) : Program Unit :=
  match validGenerators (.dynamicFunction body) expr with
  | .ok () => .done ()
  | .error .syntaxError => .raise .syntaxError
  | .error (.invalidTree nt) => .issue (.outsideFragment nt)
  | .error .stringLimit => .issue (.outsideFragment none)

namespace Generators

private def visit (check : Bool → Node → Except ε Unit) (node : Node)
    (below : List (Bool → Bool → Except ε Unit)) (outer pending : Bool) : Except ε Unit := do
  let strict := mode outer node
  check strict node
  for (child, walk) in node.children.zip below do
    walk (strict || childStrict pending node child)
      (if strict then false else pendingArrow node child)

private theorem visits_ok (check : Bool → Node → Except ε Unit) (n : Node) (a b : Bool) :
    n.fold (visit check) a b = .ok () ↔
      check (mode a n) n = .ok () ∧
      ∀ child ∈ n.children, child.fold (visit check) (mode a n || childStrict b n child)
        (if mode a n then false else pendingArrow n child) = .ok () := by
  have shape : n.fold (visit check) = visit check n (n.children.map (Node.fold (visit check))) := by
    cases n <;> simp only [Node.fold,Node.children,Supplemental.fold_children,List.map_nil]
  have many (xs : List Node) :
      (do
        for (child, run) in xs.zip (xs.map (Node.fold (visit check))) do
          run (mode a n || childStrict b n child)
            (if mode a n then false else pendingArrow n child) : Except ε Unit) = .ok () ↔
      ∀ child ∈ xs, child.fold (visit check) (mode a n || childStrict b n child)
        (if mode a n then false else pendingArrow n child) = .ok () := by
    induction xs with
    | nil => simp; rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.forIn_cons,List.forall_mem_cons]
      cases h : x.fold (visit check) (mode a n || childStrict b n x)
        (if mode a n then false else pendingArrow n x) with
      | ok u =>
        cases u
        exact ⟨fun h => ⟨rfl,ih.mp h⟩,fun h => ih.mpr h.2⟩
      | error e => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩
  rw [shape]
  change (do check (mode a n) n; _ : Except ε Unit) = .ok () ↔ _
  rw [sequence_ok]
  exact and_congr_right fun _ => many _

/-- The converse to checked_at, retaining the pending-arrow state. -/
private theorem walk {check : Bool → Node → ModuleResult Unit} {outer : Bool} {root : Node}
    (ok : ∀ path node strict, occurrence root path = some node →
      atPath outer root path = some strict → check strict node = .ok ()) :
    forEachWithMode outer root check = .ok () := by
  suffices go : ∀ a pending,
      (∀ path node strict, occurrence root path = some node →
       atPath a root path pending = some strict → check strict node = .ok ()) →
      root.fold (visit check) a pending = .ok () from go outer false ok
  clear ok
  induction root using Supplemental.childrenInduction with
  | step x ih =>
    intro a pending checked
    rw [visits_ok]
    refine ⟨checked [] x _ rfl rfl,?_⟩
    intro child mem
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
    apply ih child mem
    intro path node strict loc query
    exact checked (i::path) node strict (by simp [occurrence,slot,loc]) (by simpa [atPath,slot] using query)

private def test (strict : Bool) (n : Node) : ModuleResult Unit := do
  if GeneratorDefinition.isGenerator n then
    unless ← validGenerator strict n do throw .syntaxError

private theorem test_iff {n : Node} {strict : Bool} :
    test strict n = .ok () ↔
      (GeneratorDefinition.isGenerator n = true → validGenerator strict n = .ok true) := by
  unfold test
  cases GeneratorDefinition.isGenerator n with
  | false => exact ⟨fun _ h => (nomatch h),fun _ => rfl⟩
  | true =>
    cases validGenerator strict n with
    | error err => exact ⟨fun h => (nomatch h),fun h => (nomatch h rfl)⟩
    | ok v =>
      cases v
      · exact ⟨fun h => (nomatch h),fun h => (nomatch h rfl)⟩
      · exact ⟨fun _ _ => rfl,fun _ => rfl⟩

private theorem original (ok : DynamicAccepted f src p b e) {path : List Nat} {x : Node}
    {strict : Bool} (loc : occurrence e path = some x) (mode : atPath false e path = some strict)
    (g : GeneratorDefinition.isGenerator x = true) : validGenerator strict x = .ok true := by
  have checks := ok.expressionValid
  have complete := ok.expressionParse.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTree checkTreeMode at checks
  simp only [stable,complete,ite_true,sequence_ok] at checks
  have checked := checked_at checks.2.2 loc mode
  split at checked
  · simp [GeneratorDefinition.isGenerator,‹x.symbol = some .FunctionBody›] at g
  · simp [GeneratorDefinition.isGenerator,‹x.symbol = some .ClassTail›] at g
  · unfold checkFunction at checked
    simp only [g,ite_true] at checked
    cases h : validGenerator strict x with
    | error err => rw [h] at checked; contradiction
    | ok v => cases v <;> first | rfl | rw [h] at checked; contradiction

private theorem from_paths (enough : ∀ path x strict, occurrence e path = some x →
    atPath (hasUseStrictDirective b) e path = some strict →
    GeneratorDefinition.isGenerator x = true → validGenerator strict x = .ok true) :
    additionalCheck b e = .done () := by
  have success : validGenerators (.dynamicFunction b) e = .ok () :=
    walk (check := test) (outer := hasUseStrictDirective b) (root := e)
      (fun path x strict loc query => test_iff.mpr (enough path x strict loc query))
  unfold additionalCheck
  rw [success]

/-- A local directive in the expression's own body. The standalone
body is parsed separately by CreateDynamicFunction. -/
def directive (e : Node) : Bool :=
  e.children.any fun n => n.symbol.any isBody && hasUseStrictDirective n

private theorem active {k : GeneratorDefinitionAudit.Kind} {data : Parts} (layout : Layout k e data)
    (on : directive e = true) : hasUseStrictDirective data.body = true := by
  unfold directive at on
  rw [Ecma262.Grammar.StrictMode.any_filter_symbol,layout.nodes] at on
  have isbody : isBody k.body = true := by cases h : k.asynchronous <;> simp [GeneratorDefinitionAudit.Kind.body,h,isBody]
  have params : isBody .FormalParameters = false := rfl
  have name : isBody .BindingIdentifier = false := rfl
  cases layout with
  | named nodes id ps result => simpa [id,ps,result,isbody,params,name] using on
  | unnamed nodes ps result _ => simpa [ps,result,isbody,params] using on

private theorem enters {k : GeneratorDefinitionAudit.Kind} {data : Parts} (layout : Layout k e data)
    (on : directive e = true) {x : Node} (mem : x ∈ e.children) {tag : NT}
    (nt : x.symbol = some tag) : childStrict false e x = true := by
  have branch : x ∈ e.children.filter (·.symbol.isSome) := List.mem_filter.mpr ⟨mem,by simp [nt]⟩
  rw [layout.nodes] at branch
  suffices code : functionCode k.goal tag = true by
    unfold directive at on
    simp only [childStrict,entersStrictFunction,layout.tag.2,nt,code,on,Bool.true_and,
      Bool.false_and,Bool.or_false]
  cases layout with
  | named nodes id ps result =>
    simp only [Option.toList,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at branch
    rcases branch with rfl|rfl|rfl
    all_goals
      first | rw [id] at nt | rw [ps] at nt | rw [result] at nt
      cases nt
      rcases k with ⟨_|_,_|_⟩ <;> rfl
  | unnamed nodes ps result _ =>
    simp only [Option.toList,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at branch
    rcases branch with rfl|rfl
    all_goals
      first | rw [ps] at nt | rw [result] at nt
      cases nt
      rcases k with ⟨_|_,_|_⟩ <;> rfl

private theorem strict_child {k : GeneratorDefinitionAudit.Kind} {data : Parts} (layout : Layout k e data)
    (on : directive e = true) {x : Node} {i : Nat} {path : List Nat}
    (loc : occurrence e (i::path) = some x) (g : GeneratorDefinition.isGenerator x = true) :
    atPath false e (i::path) = some true := by
  cases slot : e.children[i]? with
  | none => simp [occurrence,slot] at loc
  | some child =>
    simp [occurrence,slot] at loc
    cases nt : child.symbol with
    | none =>
      cases child <;> try contradiction
      cases path with
      | nil => cases loc; contradiction
      | cons => simp [occurrence,Node.children] at loc
    | some tag =>
      have next := enters layout on (List.mem_of_getElem? slot) nt
      simp [atPath,slot,next]
      exact inherited loc _

private theorem layout_of (ok : DynamicAccepted f src p b e)
    (gen : DynamicAudit.generator kind = true) : ∃ k data, Layout k e data := by
  cases kind with
  | normal | asynchronous => contradiction
  | generator => exact ⟨_,(fromText ⟨false,false⟩ ok.expressionParse).layout⟩
  | asyncGenerator => exact ⟨_,(fromText ⟨true,false⟩ ok.expressionParse).layout⟩

/-- The strict-only restriction on generator names. A method has no
binding and is accordingly exempt. -/
def Binding (g : GeneratorDefinition) : Prop :=
  ∀ tree, g.binding = some tree →
    ∃ id, boundNames tree = .ok [id] ∧ id.val ≠ [101,118,97,108] ∧
      id.val ≠ [97,114,103,117,109,101,110,116,115]

def Distinct (g : GeneratorDefinition) : Prop :=
  ∃ names, boundNames g.params = .ok names ∧ names.Nodup

private def lastChecks (g : GeneratorDefinition) (strict : Bool) : ModuleResult Bool := do
  let names ← boundNames g.params
  if GeneratorDefinition.requiresUniqueParameters strict g.params then
    unless decide names.Nodup do return false
  let lexical ← lexicallyDeclaredNames g.body
  if names.any lexical.contains then return false
  return g.validReferences

private theorem last_strict {g : GeneratorDefinition} {outer : Bool}
    (ok : lastChecks g outer = .ok true) :
    lastChecks g true = .ok true ↔ Distinct g := by
  have need : GeneratorDefinition.requiresUniqueParameters true g.params = true := rfl
  unfold Distinct
  unfold lastChecks at ok ⊢
  cases ps : boundNames g.params with
  | error err => rw [ps] at ok; contradiction
  | ok names =>
    rw [ps] at ok
    by_cases unique : names.Nodup
    · simp only [bind,Except.bind,unique,decide_true,ite_true,ite_self] at ok ⊢
      exact ⟨fun _ => ⟨names,rfl,unique⟩,fun _ => ok⟩
    · simp [bind,Except.bind,pure,Except.pure,need,unique]

private theorem valid_iff (g : GeneratorDefinition) (s : Bool) :
    g.valid s = .ok true ↔
      (hasUseStrictDirective g.body && !GeneratorDefinition.simple g.params) = false ∧
      ((s || hasUseStrictDirective g.body) = true → Binding g) ∧
      lastChecks g (s || hasUseStrictDirective g.body) = .ok true := by
  unfold GeneratorDefinition.valid
  dsimp only
  generalize (s || hasUseStrictDirective g.body) = strict
  cases h : (hasUseStrictDirective g.body && !GeneratorDefinition.simple g.params) with
  | true => simp [pure,Except.pure]
  | false =>
    simp only [Bool.false_eq_true,ite_false,true_and]
    cases strict with
    | false => simp only [Bool.false_eq_true,ite_false,false_implies,true_and]; rfl
    | true =>
      simp only [ite_true,true_implies]
      cases hb : g.binding with
      | none => simp only [Binding,hb,reduceCtorEq,false_implies,implies_true,true_and]; rfl
      | some tree =>
        simp only [Binding,hb,Option.some.injEq,forall_eq']
        cases bn : boundNames tree with
        | error => simp [Bind.bind,Except.bind]
        | ok names =>
          rcases names with _|⟨id,_|rest⟩
          · simp [Bind.bind,Except.bind,ModuleNames.invalid]
          · by_cases ev : id.val = [101,118,97,108] <;>
              by_cases ar : id.val = [97,114,103,117,109,101,110,116,115] <;>
                simp [Bind.bind,Except.bind,pure,Except.pure,ev,ar,lastChecks]
          · simp [Bind.bind,Except.bind,ModuleNames.invalid]

private theorem valid_strict {g : GeneratorDefinition} {outer : Bool}
    (ok : g.valid outer = .ok true) :
    g.valid true = .ok true ↔ Binding g ∧ Distinct g := by
  rw [valid_iff] at ok ⊢
  simp only [ok.1,true_and,Bool.true_or,true_implies,last_strict ok.2.2]

private theorem names_iff {x : Node} {outer : Bool}
    (ok : validGenerator outer x = .ok true) :
    validGenerator true x = .ok true ↔
    ∀ g, GeneratorDefinition.ofNode x = .ok g → Binding g ∧ Distinct g := by
  unfold validGenerator at ok ⊢
  cases h : GeneratorDefinition.ofNode x with
  | error => rw [h] at ok; contradiction
  | ok g =>
    rw [h] at ok
    have paired := (Ecma262.Runtime.GeneratorDefinitionAudit.both g outer).mp ok
    simp only [Except.ok.injEq,forall_eq']
    exact (Ecma262.Runtime.GeneratorDefinitionAudit.both g true).trans ((and_iff_left paired.2).trans (valid_strict paired.1))

/-- New restrictions when the body fragment forces a strict pass over
the assembled expression. Only occurrences previously visited in
non-strict mode and without their own directive need new information. -/
def Additional (e : Node) : Prop :=
  ∀ path x, occurrence e path = some x → atPath false e path = some false →
    GeneratorDefinition.isGenerator x = true →
    ∀ g, GeneratorDefinition.ofNode x = .ok g →
      hasUseStrictDirective g.body = false → Binding g ∧ Distinct g

private theorem names_of {x : Node}
    (ok : validGenerator false x = .ok true)
    (data : ∀ g, GeneratorDefinition.ofNode x = .ok g →
      hasUseStrictDirective g.body = false → Binding g ∧ Distinct g) :
    validGenerator true x = .ok true := by
  apply (names_iff ok).mpr
  intro g found
  cases h : hasUseStrictDirective g.body with
  | false => exact data g found h
  | true =>
    unfold validGenerator at ok
    rw [found] at ok
    have pass := ((Ecma262.Runtime.GeneratorDefinitionAudit.both g false).mp ok).1
    have strict : g.valid true = .ok true := by
      simpa only [GeneratorDefinition.valid,h,Bool.or_true] using pass
    exact (valid_strict pass).mp strict

end Generators
open Generators

/-- The full expression passes every generator validation in its own
parse context, including nested generators. The grammar goal of this
parse is an expression, so it has no outer directive prologue. -/
theorem expression_generators (ok : DynamicAccepted f src p b e)
    (gen : DynamicAudit.generator kind = true) :
    validGenerators .script e = .ok () := by
  obtain ⟨k,data,layout⟩ := layout_of ok gen
  have seed : StrictOrigin.script.initial e = false := by
    cases layout <;> rcases k with ⟨_|_,_|_⟩ <;> rfl
  unfold validGenerators forEachWithStrictness
  rw [seed]
  exact walk (check := test) (outer := false) (root := e)
    (fun _ _ _ loc query => test_iff.mpr (original ok loc query))

theorem generators_non_strict (ok : DynamicAccepted f src p b e)
    (loose : hasUseStrictDirective b = false) :
    additionalCheck b e = .done () := by
  apply from_paths
  rw [loose]
  exact fun _ _ _ loc query => original ok loc query

/-- For either generator constructor, the standalone directive need only
imply the expression directive. In the other direction, checks in the
expression already enter strict mode for its own code. -/
theorem generators (ok : DynamicAccepted f src p b e)
    (gen : DynamicAudit.generator kind = true)
    (alignment : hasUseStrictDirective b = true → directive e = true) :
    additionalCheck b e = .done () := by
  cases strict : hasUseStrictDirective b with
  | false => exact generators_non_strict ok strict
  | true =>
    obtain ⟨k,data,layout⟩ := layout_of ok gen
    have on := alignment strict
    apply from_paths
    rw [strict]
    intro path x state loc query g
    rw [inherited loc] at query
    cases query
    cases path with
    | nil =>
      cases loc
      have pass : validGenerator (mode false e) e = .ok true :=
        original ok (path := []) rfl rfl g
      rw [layout.accepts] at pass ⊢
      simpa only [Accepts,active layout on,Bool.or_true] using pass
    | cons i path => exact original ok loc (strict_child layout on loc g) g

/-- Exact residual condition on arbitrary accepted triples, even without
a directive alignment theorem for the two parses. This characterizes
success using only binding names and parameter names at the occurrences
whose enclosing mode would change. -/
theorem generators_iff (ok : DynamicAccepted f src p b e) :
    additionalCheck b e = .done () ↔
      (hasUseStrictDirective b = true → Additional e) := by
  constructor
  · intro success strict path x loc loose isGen g found _
    have valid : forEachWithMode (hasUseStrictDirective b) e test = .ok () := by
      unfold additionalCheck at success
      cases h : validGenerators (.dynamicFunction b) e with
      | ok u => cases u; exact h
      | error err => rw [h] at success; cases err <;> cases success
    rw [strict] at valid
    have pass := test_iff.mp (checked_at valid loc (inherited loc)) isGen
    exact (names_iff (original ok loc loose isGen)).mp pass g found
  · intro extra
    cases strict : hasUseStrictDirective b with
    | false => exact generators_non_strict ok strict
    | true =>
      apply from_paths
      rw [strict]
      intro path x state loc query g
      rw [inherited loc] at query
      cases query
      obtain ⟨mode,outer⟩ := Ecma262.Runtime.AnnexC.atPath_of_occurrence loc false false
      cases mode with
      | true => exact original ok loc outer g
      | false => exact names_of (original ok loc outer g) (extra strict path x loc outer g)

end Ecma262.Runtime.DynamicCoverage
