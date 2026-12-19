module

public import Ecma262.Runtime.DynamicAudit.Constructors
public import Ecma262.Runtime.SourceSuccess

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicAudit
open Grammar Grammar.SourceCode
open SourceSuccess (bind_ok evidence issued checked no_syntax_failure)

namespace Success

variable {r : Realm} {opts : ScriptSyntax.Options} {δ : Dispatch} {h h' : Heap}
    {cfg : Config} {goal : NT} {args : List Argument} {tree : Node} {text : JSString}
    {kind : DynamicKind} {target fn : ObjectId} {p b e : Node}

theorem goal_checked (run : Runs δ h (parseGoal cfg goal args text) h' (.ok tree)) :
    h' = h ∧ ASI.RefinedText cfg goal args (UTF16.stringToCodePoints text) tree ∧
      SourceSuccess.patterns cfg.annexB tree := by
  cases run with
  | step cmd rest =>
    have data := evidence cmd
    rename_i mid response
    cases response with
    | error => exact False.elim data
    | ok payload =>
      cases payload with
      | none => cases rest
      | some t =>
        change mid = h ∧ ASI.RefinedText cfg goal args (UTF16.stringToCodePoints text) t at data
        obtain ⟨rfl,parsed⟩ := data
        simp only [Program.bind,parsed.ready,ite_true] at rest
        obtain ⟨_,_,lits,tail⟩ := bind_ok rest
        obtain ⟨rfl,regular⟩ := SourceSuccess.validated lits
        cases tail
        exact ⟨rfl,parsed,regular⟩

theorem expressions {mode : Config} {features : Features} {src : Source}
    (parse : ASI.RefinedText cfg goal args src tree)
    (literals : SourceSuccess.patterns mode.annexB tree)
    (valid : checkTree mode features tree = .ok ()) :
    ValidExpressions mode features.callTargets false tree := by
  refine ⟨?_,literals⟩
  unfold checkTree checkTreeMode at valid
  simp only [Supplemental.normalize_complete parse.complete,parse.complete,ite_true] at valid
  exact (AnnexC.sequence_ok _ _ |>.mp valid).1

theorem translation {result : Syntax.Translation ScriptSyntax.Piece}
    (run : Runs δ h (checkTranslation result) h' (.ok ())) :
    h' = h ∧ checkTranslation result = .done () := by
  cases result with
  | ok => cases run; exact ⟨rfl,rfl⟩
  | error => exact False.elim (no_syntax_failure run)

theorem last_step (run : Runs δ h (finish kind r target text p b e opts) h' (.ok fn)) :
    allPrivateIdentifiersValid e [] = true ∧
    checkTranslation (ScriptSyntax.translateBody r {annexB := r.browser} opts e) = .done () ∧
    Runs δ h (instantiate kind r target text p b) h' (.ok fn) := by
  unfold finish at run
  split at run
  · split at run
    · obtain ⟨_,u,t,closure⟩ := bind_ok run
      cases u
      obtain ⟨rfl,translated⟩ := translation t
      refine ⟨by assumption,translated,?_⟩
      cases kind <;> first | exact closure | contradiction
    · cases run
  · obtain ⟨_,u,t,rest⟩ := bind_ok run
    cases u
    obtain ⟨rfl,translated⟩ := translation t
    split at rest
    · exact ⟨by assumption,translated,rest⟩
    · cases rest

theorem labels {g l : Bool} {next : Program ObjectId}
    (run : Runs δ h (if g then if l then next else .raise .syntaxError else next) h' (.ok fn)) :
    (g = true → l = true) ∧ Runs δ h next h' (.ok fn) := by
  split at run
  · split at run
    · exact ⟨fun _ => by assumption,run⟩
    · cases run
  · exact ⟨fun _ => by contradiction,run⟩

/-- The syntax phase of a successful dynamic constructor is read-only.
The two fragments passed to OrdinaryFunctionCreate are precisely the
trees parsed before the full expression, with all three early-error
checks and all literal validations recovered from execution. -/
theorem after_hook {texts : List JSString} {body : JSString}
    {src : DynamicSource kind texts body}
    (run : Runs δ h (afterHook kind r target src.joined src.bodyParse src.full opts) h' (.ok fn)) :
    ∃ p b e, DynamicAccepted (sourceFeatures r opts) src p b e ∧ Translated r kind p b e opts ∧
      Runs δ h (instantiate kind r target src.full p b) h' (.ok fn) := by
  unfold afterHook at run
  obtain ⟨_,p,first,rest1⟩ := bind_ok run
  obtain ⟨rfl,params,pats⟩ := goal_checked first
  obtain ⟨_,u,paramCheck,rest2⟩ := bind_ok rest1
  cases u
  obtain ⟨rfl,standalone⟩ := checked paramCheck
  obtain ⟨_,u,paramTrans,rest3⟩ := bind_ok rest2
  cases u
  obtain ⟨rfl,translatedP⟩ := translation paramTrans
  obtain ⟨_,b,second,rest4⟩ := bind_ok rest3
  obtain ⟨rfl,code,bats⟩ := goal_checked second
  unfold afterBody at rest4
  obtain ⟨_,u,bodyCheck,rest5⟩ := bind_ok rest4
  cases u
  obtain ⟨rfl,validB⟩ := checked bodyCheck
  have validP := (AnnexC.sequence_ok _ _ |>.mp standalone).1
  obtain ⟨labelOk,rest7⟩ := labels rest5
  obtain ⟨_,u,bodyTrans,rest8⟩ := bind_ok rest7
  cases u
  obtain ⟨rfl,translatedB⟩ := translation bodyTrans
  obtain ⟨_,e,third,rest9⟩ := bind_ok rest8
  obtain ⟨rfl,expr,eats⟩ := goal_checked third
  obtain ⟨_,u,exprCheck,rest10⟩ := bind_ok rest9
  cases u
  obtain ⟨rfl,validE⟩ := checked exprCheck
  obtain ⟨names,translatedE,closure⟩ := last_step rest10
  exact ⟨p,b,e,⟨params,code,expr,standalone,validB,validE,
    expressions params pats validP,expressions code bats validB,expressions expr eats validE,names⟩,
    ⟨translatedP,translatedB,translatedE,labelOk⟩,closure⟩

private def Prepared (δ : Dispatch) (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .string units, .ok s => h' = h ∧ s.val = units
  | _, .ensureCompile req, out => Runs δ h (δ.host.ensureCompile req) h' out
  | _, _, _ => True

private theorem preparation {cmd : Command α} {out : Outcome α}
    (step : Executes δ h cmd h' out) : Prepared δ h h' cmd out := by
  cases step <;> try exact True.intro
  case string => exact ⟨rfl,rfl⟩
  case ensureCompile => assumption

theorem built {us : Units} (run : Runs δ h (buildString us) h' (.ok text)) :
    h' = h ∧ text.val = us := by
  cases run with
  | step cmd tail =>
    cases tail
    exact preparation cmd

theorem permitted {req : Compilation}
    (run : Runs δ h (Program.issue (.ensureCompile req)) h' (.ok ())) :
    Runs δ h (δ.host.ensureCompile req) h' (.ok ()) := by
  cases run with
  | step cmd tail =>
    cases tail
    exact preparation cmd

theorem conversions {xs : List Value} {texts : List JSString}
    (run : Runs δ h (xs.mapM (dynamicString r)) h' (.ok texts)) :
    Converted δ r h xs h' texts := by
  suffices go : ∀ acc, Runs δ h (List.mapM.loop (dynamicString r) xs acc) h' (.ok texts) →
      ∃ ys, texts = acc.reverse ++ ys ∧ Converted δ r h xs h' ys by
    obtain ⟨ys,same,steps⟩ := go [] run
    exact (show texts = ys from same).symm ▸ steps
  clear run
  induction xs generalizing h with
  | nil => intro acc work; cases work; exact ⟨[],(List.append_nil _).symm,.nil⟩
  | cons x xs ih =>
    intro acc work
    rw [List.mapM.loop] at work
    obtain ⟨mid,y,step,tail⟩ := bind_ok work
    obtain ⟨ys,same,steps⟩ := ih (h := mid) (y :: acc) tail
    exact ⟨y :: ys,by simpa using same,.cons step steps⟩

/-- A successful CreateDynamicFunction is equivalent to the ordered
conversions, approval of the exact synthesized UTF-16 source, accepted
and translatable syntax at each goal, and creation of the closure from
the separate parameter and body trees. No purity of host calls or
argument conversions is assumed. -/
theorem create_iff {ctor : ObjectId} {nt : Option ObjectId} {xs : List Value} {v : Value} :
    Runs δ h (create kind r ctor nt xs v opts) h' (.ok fn) ↔
    ∃ texts body, ∃ src : DynamicSource kind texts body, ∃ mid endArgs approvedHeap p b e,
      Converted δ r h xs mid texts ∧
      Runs δ mid (dynamicString r v) endArgs (.ok body) ∧
      Runs δ endArgs (δ.host.ensureCompile (request r xs v src)) approvedHeap (.ok ()) ∧
      DynamicAccepted (sourceFeatures r opts) src p b e ∧ Translated r kind p b e opts ∧
      Runs δ approvedHeap (instantiate kind r (nt.getD ctor) src.full p b) h' (.ok fn) := by
  constructor
  · intro run
    rw [constructor_steps (opts := opts)] at run
    obtain ⟨mid,texts,params,rest1⟩ := bind_ok run
    obtain ⟨endArgs,body,code,rest2⟩ := bind_ok rest1
    obtain ⟨_,joined,j,rest3⟩ := bind_ok rest2
    obtain ⟨rfl,joined_eq⟩ := built j
    obtain ⟨_,wrapped,w,rest4⟩ := bind_ok rest3
    obtain ⟨rfl,body_eq⟩ := built w
    obtain ⟨_,source,s,rest5⟩ := bind_ok rest4
    obtain ⟨rfl,full_eq⟩ := built s
    let src : DynamicSource kind texts body := ⟨joined,wrapped,source,joined_eq,body_eq,full_eq⟩
    obtain ⟨approvedHeap,u,hook,rest6⟩ := bind_ok rest5
    cases u
    obtain ⟨p,b,e,parsed,translated,closure⟩ := after_hook (src := src) rest6
    exact ⟨texts,body,src,mid,_,approvedHeap,p,b,e,conversions params,code,
      permitted hook,parsed,translated,closure⟩
  · rintro ⟨texts,body,src,mid,endArgs,approvedHeap,p,b,e,params,code,hook,parsed,translated,closure⟩
    exact approved params code hook (accepted parsed translated closure)

/-- A successful built-in constructor with any argument list, including
the empty list, supplies a successful run of the conformance parser for
the same source and profile. -/
theorem constructor_checked {ctor : ObjectId} {nt : Option ObjectId} {values : List Value}
    (run : Runs δ h (constructor kind r ctor nt values opts) h' (.ok fn)) :
    ∃ texts body, ∃ src : DynamicSource kind texts body, ∃ mid endArgs approvedHeap,
      Converted δ r h values.dropLast mid texts ∧
      Runs δ mid (dynamicString r (values.getLast?.getD (.string JSString.empty))) endArgs (.ok body) ∧
      Runs δ endArgs (δ.host.ensureCompile (request r values.dropLast
        (values.getLast?.getD (.string JSString.empty)) src)) approvedHeap (.ok ()) ∧
      Runs δ approvedHeap (Conformance.checkDynamic (sourceFeatures r opts) src)
        approvedHeap (.ok ()) := by
  have shape : constructor kind r ctor nt values opts =
      create kind r ctor nt values.dropLast (values.getLast?.getD (.string JSString.empty)) opts := by
    cases kind <;> rfl
  rw [shape] at run
  obtain ⟨texts,body,src,mid,endArgs,approvedHeap,_,_,_,params,code,hook,parsed,_⟩ := create_iff.mp run
  exact ⟨texts,body,src,mid,endArgs,approvedHeap,params,code,hook,dynamic_check parsed⟩

end Success
end Ecma262.Runtime.DynamicAudit
