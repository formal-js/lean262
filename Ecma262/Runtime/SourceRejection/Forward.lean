module

public import Ecma262.Runtime.SourceRejection.Refined
public import Ecma262.Runtime.Laws

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceRejection
open Grammar Conformance

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {δ : Dispatch} {h : Heap} {r : Realm} {opts : ScriptSyntax.Options}

private def validate (annexB : Bool) (literals : List Node) : Program Unit := do
  for literal in literals do
    unless ← Program.issue (.literalValid annexB literal) do return ← .raise .syntaxError

private theorem validate_bad (annexB : Bool) (xs ys : List Node)
    (available : ∀ l ∈ xs, RegExp.readable l = true)
    (bad : ∃ l ∈ xs, RegExp.literalEarlyError annexB l) :
    Runs δ h (validate annexB (xs ++ ys)) h (.error (.fault .syntaxError)) := by
  induction xs with
  | nil => simp at bad
  | cons l ls ih =>
    simp only [validate,List.cons_append,List.forIn_cons]
    by_cases err : RegExp.literalEarlyError annexB l
    · exact .step (.invalidLiteral err) .done
    have good := Classical.byContradiction fun fail =>
      err ((RegExp.literal_error_iff annexB (available l (.head _))).mpr fail)
    refine .step (.validLiteral good) (ih (fun m mem => available m (.tail _ mem)) ?_)
    obtain ⟨x,mem,failed⟩ := bad
    rcases List.mem_cons.mp mem with rfl|tail
    · contradiction
    · exact ⟨x,tail,failed⟩

/-- Either kind of definite early error suffices, regardless of whether
a disjoint literal could be converted to a String. -/
theorem checked {entry : SourceCode.Entry}
    (_parse : ASI.RefinedText (entry.config (sourceFeatures r opts)) entry.goal [] src tree)
    (bad : SourceCode.check entry (sourceFeatures r opts) tree = .error .syntaxError ∨
      ∃ lit ∈ regularExpressions tree, RegExp.literalEarlyError r.browser lit)
    (next : Program α) :
    Runs δ h (do
      sourceLiterals r.browser tree (SourceCode.check entry (sourceFeatures r opts) tree)
      checkSource r opts entry tree
      next) h (.error (.fault .syntaxError)) := by
  unfold sourceLiterals
  split
  · exact .done
  · rename_i ok
    rcases bad with err|⟨l,mem,failed⟩
    · contradiction
    · apply Runs.bind_abrupt
      exact validate_bad r.browser ((regularExpressions tree).filter RegExp.readable) _
        (fun _ p => (List.mem_filter.mp p).2)
        ⟨l,List.mem_filter.mpr ⟨mem,RegExp.readable_error failed⟩,failed⟩

def parseThen (r : Realm) (opts : ScriptSyntax.Options) (entry : SourceCode.Entry)
    (src : Source) (next : Node → Program α) : Program α := do
  let some tree ← Program.issue (.parse (entry.config (sourceFeatures r opts)) entry.goal [] src)
    | .raise .syntaxError
  unless runtimeCoversReady tree do return ← .issue (.outsideFragment tree.symbol)
  sourceLiterals r.browser tree (SourceCode.check entry (sourceFeatures r opts) tree)
  checkSource r opts entry tree
  next tree

private theorem reject (bad : rejected entry (sourceFeatures r opts) src)
    (next : Node → Program α) :
    Runs δ h (parseThen r opts entry src next) h (.error (.fault .syntaxError)) := by
  rcases bad with failure | supplemental | impossible | ⟨tree,parse,errors⟩
  · exact .step (.parseFailure failure) .done
  · exact .step (.supplementalRejected supplemental) .done
  · exact .step (.rejected impossible) .done
  · refine .step (.parse parse) ?_
    change Runs δ h (if runtimeCoversReady tree = true then _ else _) h _
    rw [ite_eq_left parse.ready]
    exact checked parse errors (next tree)

def afterScript (r : Realm) (opts : ScriptSyntax.Options) (tree : Node) : Program Node :=
  match ScriptSyntax.translatedScript r opts {annexB := r.browser} tree with
  | .error e => syntaxFailure e
  | .ok _ => pure tree

def afterModule (r : Realm) (opts : ScriptSyntax.Options) (hostDefined : Option Nat)
    (tree : Node) : Program ModuleId :=
  match ModuleBody.compile r tree opts with
  | .error e => syntaxFailure e
  | .ok code => .issue (.newModule {
      realm := r,hostDefined,
      code := .source tree code.entries (ModuleBody.containsAwait tree)})

theorem scriptCode (bad : rejected .script (sourceFeatures r opts) src) :
    Runs δ h (parseScriptCode r (.points src) opts) h (.error (.fault .syntaxError)) :=
  reject bad (afterScript r opts)

theorem moduleCode (bad : rejected .module (sourceFeatures r opts) src) :
    Runs δ h (parseModule r src hostDefined opts) h (.error (.fault .syntaxError)) :=
  reject bad (afterModule r opts hostDefined)

def diagnosed (r : Realm) (h : Heap) (o : ObjectId) : Heap :=
  h.set o (errorCell (r.errorProto (.native .syntaxError)))

theorem diagnostic (r : Realm) (h : Heap) (o : ObjectId) :
    syntaxDiagnostic r (diagnosed r h o) {first := o} := by
  simp [syntaxDiagnostic,diagnosed,Heap.get_set]

theorem report {p : Program α} (run : Runs δ h p h (.error (.fault .syntaxError)))
    (fresh : h.objects o = none) :
    Runs δ h (reportSyntaxErrors r p) (diagnosed r h o) (.ok (.error {first := o})) := by
  unfold reportSyntaxErrors
  exact Runs.bind_normal run.capture (.step (.alloc fresh) .done)

/-- No script record is created. The only write is allocation of a
SyntaxError at the chosen free address. -/
theorem script (bad : rejected .script (sourceFeatures r opts) src)
    (fresh : h.objects o = none) :
    Runs δ h (parseScript r (.points src) hostDefined opts) (diagnosed r h o)
      (.ok (.error {first := o})) :=
  report (Runs.bind_abrupt (scriptCode bad)) fresh

theorem sourceModule (bad : rejected .module (sourceFeatures r opts) src)
    (fresh : h.objects o = none) :
    Runs δ h (parseSourceModule r (.points src) hostDefined opts) (diagnosed r h o)
      (.ok (.error {first := o})) :=
  report (moduleCode bad) fresh

/-- The standard rejection branches of SourceSupport suffice, for any
language extension. No appeal to AdditionalSource is necessary. -/
theorem badScript (p : Profile) (fresh : h.objects o = none)
    (bad : rejected .script p.features src) :
    ∃ h' errors, Runs p.dispatch h (parseScript p.realm (.points src) none p.opts)
      h' (.ok (.error errors)) ∧ syntaxDiagnostic p.realm h' errors ∧ h'.scripts = h.scripts :=
  ⟨_,_,script bad fresh,diagnostic _ _ _,rfl⟩

theorem badModule (p : Profile) (fresh : h.objects o = none)
    (bad : rejected .module p.features src) :
    ∃ h' errors, Runs p.dispatch h (parseSourceModule p.realm (.points src) none p.opts)
      h' (.ok (.error errors)) ∧ syntaxDiagnostic p.realm h' errors ∧ h'.modules = h.modules :=
  ⟨_,_,sourceModule bad fresh,diagnostic _ _ _,rfl⟩

end Ecma262.Runtime.SourceRejection
