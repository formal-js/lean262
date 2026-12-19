import Checks.Arrow

namespace Checks.Dynamic
open Ecma262 Ecma262.Runtime Ecma262.Grammar

def emptyParse (c : Config) : Parse c .Script [] [] := by
  refine Derivation.call (part := []) (ts := []) (r := ⟨[],[.opt (.call .ScriptBody [])],.always⟩)
    ?_ (by simp) (.skip .done) rfl .done
  simp [productions, rulesScript]

theorem emptySource (c : Config) :
    ASI.RefinedText c .Script [] [] (root (emptyParse c)) :=
  .parsed (.eof (.inl rfl)) (emptyParse c) .finish ⟨.unchanged,rfl⟩

theorem emptyEval (r : Realm) (h : Heap) :
    Runs (ecmaDispatch r) h (performEval r (.string JSString.empty) false false)
      h (.ok .undefined) := by
  refine .step (.ensureCompile .done rfl) ?_
  exact .step (.parse (emptySource _)) .done

theorem directEval_nonstring (r : Realm) (strict : Bool) (v : Number) (h : Heap) :
    Runs (ecmaDispatch r) h (Program.issue (.directEval r (.number v) strict))
      h (.ok (.number v)) := by
  exact .step (.directEval (body := performEval r (.number v) strict true) rfl .done) .done

theorem host_denial_precedes_parse (r : Realm) (source : JSString) (h : Heap) (e : Value) :
    Runs (ecmaDispatch r {} {ensureCompile := fun _ => .fail (.thrown e)}) h
      (performEval r (.string source) false false) h (.error (.thrown e)) := by
  exact .step (.ensureCompile .done rfl) .done

theorem retained_source (r : Realm) (h : Heap) (fn : ObjectId) (c : Cell)
    (found : h.objects fn = some c) (scope : EnvId)
    (kind : c.flavor = .function (Checks.Arrow.strictSlots scope)) :
    Runs (ecmaDispatch r) h (functionToString (.object fn)) h (.ok (.string (lit "() => {}"))) := by
  refine .step (.read found) ?_
  simp only [Program.bind,kind]
  refine .step .sourceAvailable ?_
  exact .step (.string (by change 8 < 2^53; decide)) .done

theorem constructor_source :
    dynamicSource (lit "x,y") (lit "\nreturn x+y;\n") =
      (lit "function anonymous(x,y\n) {\nreturn x+y;\n}").val := by decide

end Checks.Dynamic
