module

public import Ecma262.Runtime.DynamicAudit.Success
public import Ecma262.Runtime.DynamicAudit.Eval

@[expose] public section

namespace Ecma262.Runtime.DynamicAudit
open Grammar Grammar.SourceCode

variable {opts : ScriptSyntax.Options} {r : Realm} {δ : Dispatch} {h mid endArgs checked h' : Heap} {kind : DynamicKind}
    {ctor : ObjectId} {nt : Option ObjectId} {xs : List Value} {v : Value}
    {texts : List JSString} {body : JSString} {src : DynamicSource kind texts body}
    {err : Abrupt} {out : Outcome ObjectId}

/-- Dynamic function construction with at least one argument. This
covers all four constructors both as calls and with an explicit new
target. The successful parse evidence contains three independent
derivations. Translation and the heap operations of closure creation
remain explicit premises. -/
theorem constructed {p b e : Node}
    (params : Converted δ r h xs mid texts)
    (converted : Runs δ mid (dynamicString r v) endArgs (.ok body))
    (allowed : Runs δ endArgs (δ.host.ensureCompile (request r xs v src)) checked (.ok ()))
    (parsed : DynamicAccepted (sourceFeatures r opts) src p b e)
    (translated : Translated r kind p b e opts)
    (closure : Runs δ checked (instantiate kind r (nt.getD ctor) src.full p b) h' out) :
    Runs δ h (constructor kind r ctor nt (xs ++ [v]) opts) h' out := by
  rw [argument_split (opts := opts)]
  exact approved params converted allowed (accepted parsed translated closure)

/-- Zero arguments use an empty string as the body argument, including
in the call to the host. -/
theorem constructed_empty {p b e : Node} {source : DynamicSource kind [] JSString.empty}
    (allowed : Runs δ h (δ.host.ensureCompile (request r [] (.string JSString.empty) source))
      checked (.ok ()))
    (parsed : DynamicAccepted (sourceFeatures r opts) source p b e)
    (translated : Translated r kind p b e opts)
    (closure : Runs δ checked (instantiate kind r (nt.getD ctor) source.full p b) h' out) :
    Runs δ h (constructor kind r ctor nt [] opts) h' out := by
  rw [no_arguments (opts := opts)]
  exact approved .nil .done allowed (accepted parsed translated closure)

theorem constructor_denied (params : Converted δ r h xs mid texts)
    (converted : Runs δ mid (dynamicString r v) endArgs (.ok body))
    (forbidden : Runs δ endArgs (δ.host.ensureCompile (request r xs v src)) h' (.error err))
    (valid : Host.normalOrThrow (α := Unit) (.error err) = true) :
    Runs δ h (constructor kind r ctor nt (xs ++ [v]) opts) h' (.error err) := by
  rw [argument_split (opts := opts)]
  exact denied params converted forbidden valid

end Ecma262.Runtime.DynamicAudit
