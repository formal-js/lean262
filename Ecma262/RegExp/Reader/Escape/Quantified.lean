module

public import Ecma262.RegExp.Reader.Escape.DecimalTree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Slashes.DecimalTree
open Grammar PatternGrammar
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev inner := pass (pass (pass e))
abbrev qa := reset inner
abbrev qp := reset qa
abbrev digitsEnv := bindArgs c qp [.off .Sep]

def numeralNode (ds : Source) (ns : List Node) : Node :=
  .production .DecimalDigits (input ds) digitsEnv ns

def qChildren (ds : Source) (ns : List Node) : List Node :=
  [.production .QuantifierPrefix (input (braces ds)) qp [
    .terminal (input [123]),numeralNode ds ns,.terminal (input [125])]]

def quant (ds : Source) (ns : List Node) : Node :=
  .production .Quantifier (input (braces ds)) qa (qChildren ds ns)

theorem quant_read {ds : Source} (ok : Decimal ds) :
    ∃ ns, Clean (numeralNode ds ns) ∧ Reads inner .Quantifier [] (braces ds) (qChildren ds ns) := by
  obtain ⟨ns,good,read⟩ := digits_read ok qp [.off .Sep]
  refine ⟨ns,good,?_⟩
  intro tail finish body next rest
  have innerRead : ∃ d : Chart.D c qp [.chars [123],.call .DecimalDigits [.off .Sep],.chars [125]]
      (input (braces ds) ++ tail) tail, ordered d ∧
        d.forest = [.terminal (input [123]),numeralNode ds ns,.terminal (input [125])] := by
    obtain ⟨sub,yes,tree⟩ := read
      (.chars (ps := [125]) (ts := tail) rfl .done) True.intro
    rw [show input (braces ds) = input [123] ++ (input ds ++ input [125]) by simp [input,braces],
      List.append_assoc,List.append_assoc]
    refine ⟨.chars (ps := [123]) (ts := input ds ++ (input [125] ++ tail)) rfl sub,yes,?_⟩
    simp only [Derivation.forest,tree];rfl
  obtain ⟨sub,yes,tree⟩ := innerRead
  let d : Chart.D c qa [.call .QuantifierPrefix []] (input (braces ds) ++ tail) tail :=
    .call (part := input (braces ds)) (ts := tail) (r := rulesQuantifierPrefix[3])
      (by exact List.getElem_mem ..) (by simp [rulesQuantifierPrefix]) sub rfl .done
  refine ⟨.call (part := input (braces ds)) (ts := tail) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) d rfl next,?_,?_⟩
  · simp only [ordered,d]
    exact ⟨fun no => by contradiction,⟨fun no => by contradiction,yes,True.intro⟩,rest⟩
  · change Node.production .Quantifier (input (braces ds)) qa
      [.production .QuantifierPrefix (input (braces ds)) qp sub.forest] :: next.forest = _
    rw [tree]; rfl

def slash : Node :=
  let atomEnv := pass inner
  let escapeEnv := bindArgs c atomEnv [.pass .UnicodeMode,.pass .NamedCaptureGroups]
  let charEnv := bindArgs c escapeEnv [.pass .UnicodeMode]
  let identEnv := bindArgs c charEnv [.pass .UnicodeMode]
  let sc := Node.production .SourceCharacter (input [47]) (reset identEnv) [.terminal (input [47])]
  let ident := Node.production .IdentityEscape (input [47]) identEnv [sc]
  let ch := Node.production .CharacterEscape (input [47]) charEnv [ident]
  let esc := Node.production .AtomEscape (input [47]) escapeEnv [ch]
  .production .Atom (input [92,47]) atomEnv [.terminal (input [92]),esc]

private def slashRead {body tail finish} (next : Chart.D c inner body tail finish) :
    Chart.D c inner (.call .Atom args :: body) (input [92,47] ++ tail) finish := by
  refine Derivation.call (part := input [92,47]) (ts := tail) (r := rulesAtom[2])
    (by exact List.getElem_mem ..) (by simp [rulesAtom]) ?_ rfl next
  refine .chars (ps := [92]) (ts := input [47] ++ tail) rfl ?_
  refine Derivation.call (part := input [47]) (ts := tail) (r := rulesAtomEscape[2])
    (by exact List.getElem_mem ..) (by simp [rulesAtomEscape]) ?_ rfl .done
  refine Derivation.call (part := input [47]) (ts := tail) (r := rulesCharacterEscape[5])
    (by exact List.getElem_mem ..) (by simp [rulesCharacterEscape]) ?_ rfl .done
  refine Derivation.call (part := input [47]) (ts := tail) (r := rulesIdentityEscape[2])
    (by exact List.getElem_mem ..) ?_ ?_ rfl .done
  · simp only [rulesIdentityEscape,List.getElem_cons_succ,List.getElem_cons_zero,List.mem_singleton]
    rintro _ _ ⟨⟩; rfl
  exact Derivation.call (part := input [47]) (ts := tail) (r := ⟨[],_,_⟩)
    (.head _) (by simp) (.char rfl .done) rfl .done

def whole (ds : Source) (ns : List Node) : Node :=
  let ts := input (short ds)
  let sub := Node.production .Term ts inner [slash,quant ds ns]
  let alt := Node.production .Alternative ts (pass (pass e))
    [.production .Alternative [] (pass (pass (pass e))) [],sub]
  .production .Pattern ts e [.production .Disjunction ts (pass e) [alt]]

theorem tree (ds : Source) (ok : Decimal ds) :
    ∃ ns, Clean (numeralNode ds ns) ∧ ∃ d : Parse c .Pattern flags (input (short ds)),
      ordered d ∧ root d = whole ds ns := by
  obtain ⟨ns,valid,quantifier⟩ := quant_read ok
  obtain ⟨q,yes,eq⟩ := quantifier (Derivation.done (ts := [])) True.intro
  let ts := input (short ds)
  have termTree : (slashRead q).forest = [slash,quant ds ns] := by
    change slash :: q.forest = _
    rw [eq]; rfl
  have termOrder : ordered (slashRead q) := by
    simp [slashRead,ordered,firstMatch,orderedChoice,c,config]; exact yes
  let term : Chart.D c (pass (pass e)) [.call .Term args] (ts ++ []) [] :=
    .call (part := ts) (ts := []) (r := rulesTerm[2]) (by exact List.getElem_mem ..)
      (by simp [rulesTerm]) (slashRead q) rfl .done
  let body : Chart.D c (pass (pass e)) [.call .Alternative args,.call .Term args] (ts ++ []) [] :=
    .call (part := []) (ts := ts ++ []) (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl term
  let alt : Chart.D c (pass e) [.call .Alternative args] (ts ++ []) [] :=
    .call (part := ts) (ts := []) (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) body rfl .done
  let disj : Chart.D c e [.call .Disjunction args] (ts ++ []) [] :=
    .call (part := ts) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) alt rfl .done
  let result : Parse c .Pattern flags (ts ++ []) :=
    .call (part := ts) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) disj rfl .done
  refine ⟨ns,valid,?_⟩
  change ∃ d : Parse c .Pattern flags ts, ordered d ∧ root d = whole ds ns
  rw [← List.append_nil ts]
  refine ⟨result,?_,?_⟩
  · simp [result,disj,alt,body,term,ordered,firstMatch,orderedChoice,c,config]; exact termOrder
  · have one : root result = .production .Pattern (ts ++ []) e disj.forest := rfl
    rw [one]
    let make : List Node → Node := fun xs => .production .Pattern ts e [.production .Disjunction ts (pass e)
      [.production .Alternative ts (pass (pass e)) [.production .Alternative [] inner [],.production .Term ts inner xs]]]
    simp only [disj,alt,body,term,Derivation.forest,List.append_nil]
    exact congrArg make termTree

theorem clean {ds ns} (h : Clean (numeralNode ds ns)) : Clean (whole ds ns) := by
  constructor
  · change 0 + [0 + [0 + [0,0 + [0,0 + [0 + [0,countLeftCapturingParensWithin (numeralNode ds ns),0].sum].sum].sum].sum].sum].sum = 0
    rw [h.count];rfl
  · intro path
    let atDigit := groups (numeralNode ds ns) (path ++ [0] ++ [0] ++ [1] ++ [1] ++ [0] ++ [1])
    change (((((atDigit ++ []) ++ []) ++ []) ++ []) ++ []) ++ [] = []
    unfold atDigit
    rw [h.names];rfl
  · intro pat
    let step := fun x => true && [x].all id
    let pair := fun x => true && [true,x].all id
    change step (step (pair (pair (step (true && [true,early pat (numeralNode ds ns),true].all id))))) = true
    rw [h.valid]
    rfl

theorem group_names {ds ns} (h : Clean (whole ds ns)) : namedGroups (whole ds ns) = some [] := by
  have no : locatedNodes .GroupSpecifier (whole ds ns) = [] := h.names []
  rw [namedGroups,no]
  rfl

theorem valid_compact {ds ns} (h : Clean (whole ds ns)) : validPattern false (whole ds ns) = true := by
  have ng : validGroupNames (whole ds ns) = true := by rw [validGroupNames,group_names h];rfl
  let t := whole ds ns
  change (if decide (countLeftCapturingParensWithin t < 2^32 - 1) && validGroupNames t then
    t.fold (fun node below => validPatternNode false false t (countLeftCapturingParensWithin t) node &&
      below.all id) else false) = true
  rw [ng,h.count]
  exact h.valid _

theorem compile_quant (n : Nat) (ns : List Node) :
    compileQuantifier (quant (numeral n) ns) = some ⟨n,some n,true⟩ := by
  let k := numeralValue 10 (spelling (input (numeral n)))
  change some (Quantifier.mk k (some k) true) = _
  unfold k
  rw [Notation.spelling_input,(numeral_ok n).2]

theorem compact_count (n : Nat) (ns : List Node) :
    (shape false (whole (numeral n) ns)).bind (Runs.count 47) = some n := by
  let q := quant (numeral n) ns
  change Runs.count 47 (.sequence .empty
      (.quantified (.literal (some 47)) (some 0) (compileQuantifier q) 0)) = some n
  rw [show compileQuantifier q = _ from compile_quant n ns]
  simp [Runs.count]; rfl

end Ecma262.RegExp.Reader.Respell.Slashes.DecimalTree
