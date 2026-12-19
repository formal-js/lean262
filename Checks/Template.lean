import Ecma262.Runtime.Template

namespace Checks.Template
open Ecma262 Ecma262.Runtime Ecma262.Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def lexical (nt : NT) (ps : List CodePoint) (children : List Node) : Node :=
  .production nt (input ps) (fun _ => false) children

def chars (ps : List CodePoint) (children : List Node) : Node :=
  lexical .TemplateCharacters ps [lexical .TemplateCharacter ps children]

def noSub (ps : List CodePoint) (inside : Node) : Node :=
  let text := [96] ++ ps ++ [96]
  let delim := Node.terminal (input [96])
  .token .NoSubstitutionTemplate {text}
    [lexical .NoSubstitutionTemplate text [delim,inside,delim]]

def literal (tagged : Bool) (tok : Node) : Node :=
  .production .TemplateLiteral tok.span (fun p => tagged && p == .Tagged) [tok]

def invalid := noSub [92,120] (chars [92,120]
  [.terminal (input [92]),lexical .NotEscapeSequence [120] [.terminal (input [120])]])

theorem invalid_cooked_preserves_raw :
    templateParts (literal true invalid) = some [⟨none,lit "\\x"⟩] := by decide

theorem invalid_only_tagged :
    validTemplate (literal true invalid) = true ∧
    validTemplate (literal false invalid) = false := by decide

def crlf := lexical .LineTerminatorSequence [13,10]
  [.terminal (input [13]),.terminal (input [10])]

theorem line_break :
    templatePart (noSub [13,10] (chars [13,10] [crlf])) =
      some ⟨some (lit "\n"),lit "\n"⟩ := by decide

theorem continuation :
    templatePart (noSub [92,13,10] (chars [92,13,10]
      [lexical .LineContinuation [92,13,10] [.terminal (input [92]),crlf]])) =
      some ⟨some JSString.empty,lit "\\\n"⟩ := by decide

theorem normalize_line_endings :
    Grammar.Template.rawUnits [13,13,10,10,8232,8233,55300,128512] =
      [10,10,10,8232,8233,55300,55357,56832] := by decide

def escapedCR := lexical .TemplateEscapeSequence [114]
  [lexical .CharacterEscapeSequence [114]
    [lexical .SingleEscapeCharacter [114] [.terminal (input [114])]]]

theorem escaped_cr_is_not_a_source_cr :
    templatePart (noSub [92,114] (chars [92,114] [.terminal (input [92]),escapedCR])) =
      some ⟨some (lit "\r"),lit "\\r"⟩ := by decide

theorem expression_is_a_boundary (ts : Stream) (env : Env) (children : List Node) :
    templateTokens (.production .Expression ts env children) = [] := rfl

variable {δ : Dispatch} {h h₁ h₂ h₃ : Heap} {r : Realm} {site : TemplateSite}
  {parts : List TemplatePart} {template rawObj : ObjectId}

theorem cache_hit (seen : h.templates r.identity site = some template) :
    Runs δ h (getTemplateObject r site parts) h (.ok template) := by
  refine .step .templateObject ?_
  rw [seen]
  exact .done

theorem publish_after_initialization (missing : h.templates r.identity site = none)
    (first : Runs δ h (arrayCreate r parts.length) h₁ (.ok template))
    (second : Runs δ h₁ (arrayCreate r parts.length) h₂ (.ok rawObj))
    (complete : Runs δ h₂ (initializeTemplate template rawObj parts) h₃ (.ok ()))
    (fresh : h₃.templates r.identity site = none) :
    Runs δ h (getTemplateObject r site parts)
      {h₃ with templates := fun i s =>
        if i = r.identity ∧ s = site then some template else h₃.templates i s}
      (.ok template) := by
  refine .step .templateObject ?_
  rw [missing]
  apply Runs.bind_normal first
  apply Runs.bind_normal second
  apply Runs.bind_normal complete
  exact .step (.cacheTemplate fresh) .done

theorem undefined_index (raw : JSString) (i : Nat) (k : Key)
    (name : Runs δ h (indexKey i) h₁ (.ok k))
    (cooked : Executes δ h₁ (.invoke template (.defineOwn k
      ⟨.data (some .undefined) (some false),some true,some false⟩)) h₂ (.ok true))
    (rawDef : Executes δ h₂ (.invoke rawObj (.defineOwn k
      ⟨.data (some (.string raw)) (some false),some true,some false⟩)) h₃ (.ok true)) :
    Runs δ h (defineTemplateEntry template rawObj i ⟨none,raw⟩) h₃ (.ok ()) := by
  apply Runs.bind_normal name
  exact .step cooked (.step rawDef .done)

def empty : TemplatePart := ⟨some JSString.empty,JSString.empty⟩

theorem coercion_precedes_next_expression (sym : SymbolId) (second : Evaluation) :
    templateEvaluation r [empty,empty,empty] [.done (.value (.symbol sym)),second] =
      .raise .typeError := rfl

theorem left_to_right :
    Runs δ h (templateEvaluation r [empty,⟨some (lit "x"),lit "x"⟩,empty]
      [.done (.value (.string (lit "a"))),.done (.value (.string (lit "b")))])
      h (.ok (.value (.string (lit "axb")))) :=
  by
    refine .step (.string (us := [120,98]) (by decide)) ?_
    refine .step (.string (us := [120,98]) (by decide)) ?_
    refine .step (.string (us := [97,120,98]) (by decide)) ?_
    exact .done

theorem tagged_preserves_symbols (sym : SymbolId)
    (seen : h.templates r.identity site = some template) :
    Runs δ h (templateArguments r site [empty,empty] [.done (.value (.symbol sym))])
      h (.ok [.object template,.symbol sym]) := by
  apply Runs.bind_normal (cache_hit seen)
  exact .done

theorem tag_error_before_lookup (e : Abrupt) (subs : List Evaluation) (tail : Bool) :
    taggedTemplate r (.fail e) site parts subs tail = .fail e := rfl

theorem substitutions_before_callable_check (v : Value)
    (seen : h.templates r.identity site = some template) :
    Runs δ h (taggedTemplate r (.done (.value .null)) site [empty,empty]
      [.fail (.thrown v)] false) h (.error (.thrown v)) := by
  refine .step .templateObject ?_
  rw [seen]
  exact .done

theorem method_receiver (obj fn : ObjectId) (name : JSString) (cell : Cell) (answer : Value)
    (method : Executes δ h (.invoke obj (.get (.str name) (.object obj))) h₁ (.ok (.object fn)))
    (seen : h₁.templates r.identity site = some template)
    (live : h₁.objects fn = some {cell with callable := true})
    (called : Executes δ h₁ (.invoke fn (.call (.object obj) [.object template])) h₂ (.ok answer)) :
    Runs δ h (taggedTemplate r
      (.done (.ref (evaluatePropertyAccessWithIdentifierKey (.object obj) name false)))
      site [empty] [] false) h₂ (.ok (.value answer)) := by
  refine .step method (.step .templateObject ?_)
  rw [seen]
  exact .step (.read live) (.step (.read live) (.step called .done))

theorem freeze_order (h₄ : Heap) (part : TemplatePart)
    (entry : Runs δ h (defineTemplateEntry template rawObj 0 part) h₁ (.ok ()))
    (rawFrozen : Runs δ h₁ (setIntegrityLevel rawObj .frozen) h₂ (.ok true))
    (rawProperty : Executes δ h₂ (.invoke template (.defineOwn (key "raw")
      ⟨.data (some (.object rawObj)) (some false),some false,some false⟩)) h₃ (.ok true))
    (frozen : Runs δ h₃ (setIntegrityLevel template .frozen) h₄ (.ok true)) :
    Runs δ h (initializeTemplate template rawObj [part]) h₄ (.ok ()) := by
  unfold initializeTemplate
  simp only [List.zipIdx,List.forIn_cons,List.forIn_nil]
  simp only [bind,Program.bind_assoc]
  apply Runs.bind_normal entry
  apply Runs.bind_normal rawFrozen
  refine .step rawProperty ?_
  apply Runs.bind_normal frozen
  exact .done

end Checks.Template
