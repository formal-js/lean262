module

public import Ecma262.Runtime.Conformance
public import Ecma262.Runtime.Conventions
public import Ecma262.Runtime.StrictMode.Traversal

@[expose] public section

namespace Ecma262.Runtime.SourceSuccess
open Grammar Grammar.SourceCode

variable {δ : Dispatch} {h h' : Heap} {tree : Node} {cfg : Config} {annexB : Bool}

theorem bind_ok {p : Program α} {k : α → Program β} {y : β}
    (run : Runs δ h (Program.bind p k) h' (.ok y)) :
    ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) h' (.ok y) := Conventions.bind_ok_split run

theorem uncapture {p : Program α} {out : Outcome α}
    (run : Runs δ h p.capture h' (.ok out)) : Runs δ h p h' out := by
  induction p generalizing h with
  | endWith result => cases run; exact .done
  | step cmd next ih => cases run with | step cmd tail => exact .step cmd (ih _ tail)
  | saveGenerator g ctx task next _ ih =>
    cases run with | saveGenerator fresh tail => exact .saveGenerator fresh (ih _ tail)
  | startAsync ctx cap task next _ ih =>
    cases run with | startAsync start tail => exact .startAsync start (ih _ tail)
  | loop state body next _ ih => cases run with | loop steps tail => exact .loop steps (ih _ tail)

/-- A successful parser return cannot have passed through allocation of
a SyntaxError diagnostic. Recover the actual work with the same heaps. -/
theorem reported {r : Realm} {p : Program α} {x : α}
    (run : Runs δ h (reportSyntaxErrors r p) h' (.ok (.ok x))) :
    Runs δ h p h' (.ok x) := by
  unfold reportSyntaxErrors at run
  obtain ⟨mid,out,first,rest⟩ := bind_ok run
  cases out with
  | ok a => cases rest; exact uncapture first
  | error err =>
    cases err <;> try cases rest
    case fault f =>
      cases f <;> cases rest
      case syntaxError.step effect tail =>
        obtain ⟨_,_,_,last⟩ := bind_ok tail
        cases last

/-- Evidence carried by the parser commands. Matching on the command
first retains its result type, including for the polymorphic gap command. -/
def Evidence (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .outsideFragment _, _ => False
  | _, .literalValid mode lit, .ok true => h' = h ∧ RegExp.isValidRegularExpressionLiteral mode lit
  | _, .literalValid _ _, .ok false => h' = h
  | _, .literalValid .., .error _ => False
  | _, .parse c g args src, .ok (some t) => h' = h ∧ ASI.RefinedText c g args src t
  | _, .parse .., .ok none => h' = h
  | _, .parse .., .error _ => False
  | _, .newScript x, .ok id => h.scripts id = none ∧ h'.scripts id = some x
  | _, .newModule x, .ok id => h.modules id = none ∧ h'.modules id = some x
  | _, _, _ => True

theorem evidence {cmd : Command α} {out : Outcome α} (step : Executes δ h cmd h' out) :
    Evidence h h' cmd out := by
  cases step <;> try exact True.intro
  case validLiteral ok => exact ⟨rfl,ok⟩
  case invalidLiteral => rfl
  case parse p => exact ⟨rfl,p⟩
  case parseFailure => rfl
  case rejected => rfl
  case supplementalRejected => rfl
  case newScript fresh => exact ⟨fresh,by simp⟩
  case newModule fresh => exact ⟨fresh,by simp [Heap.setModule]⟩

theorem issued {cmd : Command α} {out : Outcome α} (run : Runs δ h (Program.issue cmd) h' out) :
    Evidence h h' cmd out := by
  cases run with
  | step cmd tail => cases tail; exact evidence cmd

def patterns (annexB : Bool) (tree : Node) : Prop :=
  tree.fold fun node below => match node with
    | .token .RegularExpressionLiteral .. => RegExp.isValidRegularExpressionLiteral annexB node
    | _ => ∀ p ∈ below, p

/-- All literals below the root are covered, even when they are contained
in functions whose bodies will only be executed on a later call. -/
theorem pattern_coverage (checked : ∀ lit ∈ Conformance.regularExpressions tree,
    RegExp.isValidRegularExpressionLiteral annexB lit) : patterns annexB tree := by
  induction tree using Supplemental.childrenInduction with
  | step node ih =>
    have sub (children : List Node)
        (checks : ∀ lit ∈ (children.map Conformance.regularExpressions).flatten,
          RegExp.isValidRegularExpressionLiteral annexB lit)
        (runs : ∀ c ∈ children, (∀ lit ∈ Conformance.regularExpressions c,
          RegExp.isValidRegularExpressionLiteral annexB lit) → patterns annexB c) :
        ∀ p ∈ children.map (patterns annexB), p := by
      intro p mem
      obtain ⟨c,member,rfl⟩ := List.mem_map.mp mem
      apply runs c member
      intro l atChild
      exact checks l (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem member,atChild⟩)
    cases node with
    | terminal => simp [patterns,Node.fold]
    | production nt span env cs =>
      unfold patterns
      unfold Conformance.regularExpressions at checked
      rw [Node.fold,Supplemental.fold_children] at checked ⊢
      exact sub cs checked ih
    | token nt t cs =>
      by_cases re : nt = .RegularExpressionLiteral
      · subst nt
        exact checked _ (.head _)
      · unfold patterns
        unfold Conformance.regularExpressions at checked
        rw [Node.fold,Supplemental.fold_children] at checked ⊢
        split at checked
        · rename_i eq; exact False.elim (re (Node.token.inj eq).1)
        split
        · rename_i eq; exact False.elim (re (Node.token.inj eq).1)
        exact sub cs checked ih

/-- Successful validation reads only the regular expression commands.
The parser's heap is unchanged and every literal has a grammar witness. -/
theorem validated (run : Runs δ h (validateLiterals annexB tree) h' (.ok ())) :
    h' = h ∧ patterns annexB tree := by
  suffices go : ∀ xs : List Node,
      Runs δ h (do
        for literal in xs do
          unless ← Program.issue (.literalValid annexB literal) do
            return ← .raise .syntaxError) h' (.ok ()) →
      h' = h ∧ ∀ lit ∈ xs, RegExp.isValidRegularExpressionLiteral annexB lit from
    ⟨(go _ run).1,pattern_coverage fun l m => (go _ run).2 l (mem_literalOrder.mpr m)⟩
  intro xs
  induction xs with
  | nil => intro r; cases r; exact ⟨rfl,by simp⟩
  | cons x xs ih =>
    simp only [List.forIn_cons]
    intro r
    cases r with
    | step effect rest =>
      have data := evidence effect
      rename_i mid response
      cases response with
      | error e => exact False.elim data
      | ok value =>
        cases value with
        | false => cases rest
        | true =>
          change mid = h ∧ RegExp.isValidRegularExpressionLiteral annexB x at data
          obtain ⟨rfl,ok⟩ := data
          have next := ih rest
          exact ⟨next.1,List.forall_mem_cons.mpr ⟨ok,next.2⟩⟩

theorem sourceValidated {result : ModuleResult Unit}
    (run : Runs δ h (sourceLiterals annexB tree result) h' (.ok ())) :
    h' = h ∧ patterns annexB tree := by
  unfold sourceLiterals at run
  split at run
  · cases run
  · exact validated run

theorem accepted {entry : Entry} {features : Features} {src : Source}
    (parsed : ASI.RefinedText (entry.config features) entry.goal [] src tree)
    (checked : check entry features tree = .ok ())
    (literals : patterns features.annexB tree) :
    Accepted entry features src tree := by
  refine ⟨parsed,checked,?_,literals⟩
  unfold check checkMode at checked
  rw [AnnexC.sequence_ok] at checked
  have body := checked.1
  unfold checkTreeMode at body
  simp only [Supplemental.normalize_complete parsed.complete,parsed.complete,ite_true] at body
  rw [AnnexC.sequence_ok] at body
  exact body.1

end Ecma262.Runtime.SourceSuccess
