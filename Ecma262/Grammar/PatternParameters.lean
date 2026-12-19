module

public import Ecma262.Grammar.Tree
public import Ecma262.RegExp.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.PatternParameters

def named (b : Bool) : Argument :=
  if b then .on .NamedCaptureGroups else .off .NamedCaptureGroups

def targets (p : Param) : Argument → Bool
  | .on q | .off q | .pass q => decide (q = p)

def supplied (p : Param) (args : List Argument) := args.any (targets p)

private theorem lookup_bind (c : Config) (env : Env) (args : List Argument) (p : Param) :
    bindArgs c env args p =
      match args.find? (targets p) with
      | some (.on _) => true
      | some (.off _) => false
      | some (.pass _) => env p
      | none => false := by
  rfl

/-- A site where a callee reads a grammatical parameter that the
generated occurrence of the reference does not supply. -/
structure Omission where
  caller : NT
  callee : NT
  missing : Param
  deriving DecidableEq

private def propagated : Atom → List Param
  | .opt atom => propagated atom
  | .call _ args | .token _ args => args.filterMap fun
      | .pass p => some p
      | _ => none
  | _ => []

/-- A parameter can only affect a generated production choice through
a guard or by forwarding it to another nonterminal. -/
def reads (g : NT → List Rule) (nt : NT) : List Param :=
  ((g nt).flatMap fun rule =>
    rule.conditions.map Prod.fst ++ rule.rhs.flatMap propagated).eraseDups

private def inspect (g : NT → List Rule) (caller : NT) : Atom → List Omission
  | .opt atom => inspect g caller atom
  | .call child args | .token child args =>
    (reads g child).filterMap fun p =>
      if supplied p args then none else some ⟨caller,child,p⟩
  | _ => []

def omissionsAt (g : NT → List Rule) (nt : NT) : List Omission :=
  (g nt).flatMap fun rule => rule.rhs.flatMap (inspect g nt)

def symbols : List NT :=
  (List.range (NT.ClassControlLetter.ctorIdx + 1)).map NT.ofNat

theorem all_symbols (nt : NT) : nt ∈ symbols := by
  have inv : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  refine List.mem_map.mpr ⟨nt.ctorIdx, List.mem_range.mpr ?_, inv⟩
  cases nt <;> decide

def omissions (cfg : Config) : List Omission := symbols.flatMap (omissionsAt (productions cfg))

def browserOmissions : List Omission :=
  [⟨.NonemptyClassRangesNoDash,.ClassAtomNoDash,.NamedCaptureGroups⟩,
   ⟨.NonemptyClassRangesNoDash,.ClassAtomNoDash,.NamedCaptureGroups⟩,
   ⟨.ClassAtom,.ClassAtomNoDash,.NamedCaptureGroups⟩,
   ⟨.ClassSetCharacter,.CharacterEscape,.NamedCaptureGroups⟩]

/-- The choice of an omitted parameter has no effect on explicitly
supplied parameters, including a forwarded false value. -/
theorem explicit_binding (c : Config) (env : Env) (args : List Argument)
    (b : Bool) (p : Param) :
    bindArgs c env (args ++ [named b]) p =
      if p = .NamedCaptureGroups ∧ supplied p args = false then b else bindArgs c env args p := by
  rw [lookup_bind,List.find?_append,lookup_bind]
  cases h : args.find? (targets p) with
  | some a =>
    have present : supplied p args = true := List.any_eq_true.mpr (List.find?_isSome.mp (by rw [h]; rfl))
    cases a <;> simp [present]
  | none =>
    have missing : supplied p args = false := List.any_eq_false.mpr (List.find?_eq_none.mp h)
    by_cases eq : p = .NamedCaptureGroups
    · subst p; cases b <;> simp [named,targets,missing]
    · cases b <;> simp [named,List.find?,targets,eq,Ne.symm eq]

theorem omitted_binding (c : Config) (env : Env) (args : List Argument) (p : Param)
    (missing : supplied p args = false) :
    bindArgs c env args p = false := by
  unfold supplied at missing
  rw [List.any_eq_false,←List.find?_eq_none] at missing
  rw [lookup_bind,missing]

theorem caller_parameter (c : Config) (env : Env) (args : List Argument)
    (missing : supplied .NamedCaptureGroups args = false) :
    bindArgs c env (args ++ [.pass .NamedCaptureGroups]) .NamedCaptureGroups =
      env .NamedCaptureGroups := by
  unfold supplied at missing
  rw [List.any_eq_false,←List.find?_eq_none] at missing
  rw [lookup_bind,List.find?_append,missing]
  rfl

/-- Under grammatical parameter expansion (sec-grammatical-parameters),
an omitted flag selects the same nonterminal as an explicit tilde. -/
theorem literal_equiv (c : Config) (env : Env) (args : List Argument) (p : Param) :
    bindArgs c env args = bindArgs c env (args ++ [.off p]) := by
  funext q
  rw [lookup_bind,lookup_bind,List.find?_append]
  cases h : args.find? (targets q) with
  | some a => cases a <;> rfl
  | none =>
    by_cases eq : p = q
    · subst q; simp [targets]
    · simp [List.find?,targets,eq]

/-- The alternative spelling that would explicitly thread the Pattern
goal's named-capture mode through a missing argument. This comparison
does not modify the grammar used by ParsePattern. -/
def ambientArgs (c : Config) (args : List Argument) : List Argument :=
  args ++ [named (c.annexB && c.namedCaptures)]

theorem literal_diff (c : Config) (env : Env) (args : List Argument) :
    bindArgs c env args ≠ bindArgs c env (ambientArgs c args) ↔
    c.annexB = true ∧ c.namedCaptures = true ∧ supplied .NamedCaptureGroups args = false := by
  unfold ambientArgs
  constructor
  · intro diff
    apply Classical.byContradiction
    intro no
    apply diff
    funext p
    rw [explicit_binding]
    split
    · rename_i h
      rcases h with ⟨rfl,absent⟩
      rw [omitted_binding _ _ _ _ absent]
      cases ha : c.annexB <;> cases hn : c.namedCaptures <;>
        first | rfl | exact False.elim (no ⟨ha,hn,absent⟩)
    · rfl
  · rintro ⟨a,n,h⟩ eq
    have test := congrFun eq .NamedCaptureGroups
    rw [explicit_binding,omitted_binding _ _ _ _ h] at test
    simp [a,n,h] at test

private def setOnly (nt : NT) : Bool :=
  decide (NT.ClassSetExpression.ctorIdx ≤ nt.ctorIdx ∧ nt.ctorIdx ≤ NT.ClassSetCharacter.ctorIdx)

private def setsEnabled : Argument → Bool
  | .on .UnicodeSetsMode => true
  | _ => false

private def outsideSets : Atom → Bool
  | .call nt args | .token nt args => !setOnly nt && !(args.any setsEnabled)
  | .opt atom => outsideSets atom
  | _ => true

private def preservesSetsOff (g : NT → List Rule) : Bool :=
  symbols.all fun nt => setOnly nt || (g nt).all fun r =>
    r.conditions.contains (.UnicodeSetsMode,true) || r.rhs.all outsideSets

private theorem setsOff (env : Env) (cfg : Config) (args : List Argument)
    (off : env .UnicodeSetsMode = false) (disabled : args.any setsEnabled = false) :
    bindArgs cfg env args .UnicodeSetsMode = false := by
  rw [lookup_bind]
  cases eq : args.find? (targets .UnicodeSetsMode) with
  | none => rfl
  | some arg =>
    have member := List.mem_of_find?_eq_some eq
    have found := List.find?_some eq
    have rejected := List.any_eq_false.mp disabled _ member
    cases arg with
    | on p =>
      simp [targets] at found
      subst p
      contradiction
    | off => rfl
    | pass => exact off

private theorem beneath (xs : List Node) (nt : NT) :
    (Node.foldChildren (fun node children =>
      node.symbol == some nt || children.any id) xs).any id = xs.any (Node.contains nt) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Node.foldChildren,List.any_cons,List.any_cons,ih]
    rfl

private theorem noClassSets (d : Derivation cfg g env body ts rest)
    (closed : preservesSetsOff g = true) (off : env .UnicodeSetsMode = false)
    (ok : body.all outsideSets = true) :
    d.forest.any (Node.contains .ClassSetCharacter) = false := by
  induction d with
  | done => rfl
  | chars _ _ ih | char _ _ ih | word _ _ ih
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact ih off (Bool.and_eq_true_iff.mp ok).2
  | take _ ih => exact ih off ok
  | @call nt r rho args _ _ _ _ member enabled sub _ next below later =>
    obtain ⟨current,tail⟩ := Bool.and_eq_true_iff.mp ok
    simp only [outsideSets,Bool.and_eq_true,Bool.not_eq_true'] at current
    have valid := List.all_eq_true.mp closed nt (all_symbols nt)
    simp only [current.1,Bool.false_or] at valid
    have childOK := List.all_eq_true.mp valid _ member
    have childOff := setsOff rho cfg args off current.2
    have childOutside := (Bool.or_eq_true_iff.mp childOK).resolve_left fun guard =>
      Bool.noConfusion (childOff.symm.trans (enabled _ _ (List.contains_iff_mem.mp guard)))
    have distinct : nt ≠ .ClassSetCharacter := by rintro rfl; contradiction
    rw [Derivation.forest,List.any_cons,later off tail]
    simp only [Node.contains,Node.fold]
    rw [beneath,below childOff childOutside]
    simp [Node.symbol,beq_eq_false_iff_ne.mpr (show some nt ≠ some NT.ClassSetCharacter by simp [distinct])]
  | @token rho nt args _ _ _ _ sub next below later =>
    obtain ⟨current,tail⟩ := Bool.and_eq_true_iff.mp ok
    have childOutside : [.call nt args].all outsideSets = true :=
      Bool.and_eq_true_iff.mpr ⟨current,rfl⟩
    have distinct : nt ≠ .ClassSetCharacter := by rintro rfl; contradiction
    rw [Derivation.forest,List.any_cons,later off tail]
    simp only [Node.contains,Node.fold]
    rw [beneath,below off childOutside]
    simp [Node.symbol,beq_eq_false_iff_ne.mpr (show some nt ≠ some NT.ClassSetCharacter by simp [distinct])]

set_option maxRecDepth 8192 in
private theorem bmpClosure : preservesSetsOff (productions {annexB := true}) = true := by
  decide +kernel

/-- The fourth omitted parameter is in a Unicode sets production. No
BMP Pattern can use that reference, with or without named groups. -/
theorem noBMPClassSetCharacter (d : Parse
    (RegExp.PatternGrammar.config true false active count) .Pattern
    (RegExp.PatternGrammar.arguments false false active) ts) :
    (root d).contains .ClassSetCharacter = false := by
  have grammar : productions (RegExp.PatternGrammar.config true false active count) =
      productions {annexB := true} := by funext nt; cases nt <;> rfl
  have ok := noClassSets d (by rw [grammar]; exact bmpClosure) rfl (by cases active <;> rfl)
  cases d with
  | call _ _ _ _ tail =>
    cases tail
    simp only [Derivation.forest,List.any_cons,List.any_nil,Bool.or_false] at ok
    exact ok

private def rebind (sub : Derivation c g old rhs ts rest) (same : old = new) :
    Derivation c g new rhs ts rest := same ▸ sub

private theorem rebind_forest (sub : Derivation c g old rhs ts rest) (same : old = new) :
    (rebind sub same).forest = sub.forest := by cases same; rfl

private theorem rebind_ordered (sub : Derivation c g old rhs ts rest) (same : old = new) :
    RegExp.PatternGrammar.ordered (rebind sub same) ↔ RegExp.PatternGrammar.ordered sub := by
  cases same
  rfl

def respell (d : Parse c nt args ts)
    (same : bindArgs c (fun _ => false) args = bindArgs c (fun _ => false) args') :
    Parse c nt args' ts :=
  match d with
  | .call member enabled sub check .done =>
    .call member (fun p b mem => (congrFun same p).symm.trans (enabled p b mem))
      (rebind sub same) check .done

theorem respell_root (d : Parse c nt args ts)
    (same : bindArgs c (fun _ => false) args = bindArgs c (fun _ => false) args') :
    root (respell d same) = root d := by
  cases d with
  | call _ _ _ _ tail =>
    cases tail
    simp only [respell,root,rebind_forest,same]

theorem respell_ordered (d : Parse c nt args ts)
    (same : bindArgs c (fun _ => false) args = bindArgs c (fun _ => false) args') :
    RegExp.PatternGrammar.ordered (respell d same) ↔ RegExp.PatternGrammar.ordered d := by
  cases d with
  | call _ _ _ _ tail =>
    cases tail
    simp only [respell,RegExp.PatternGrammar.ordered,rebind_ordered,same]

/-- Adding an explicit parameter equal to the implicit value preserves
the whole parse tree, including the environment inspected by early
errors. The exact same rule selections satisfy Annex B priority. -/
theorem same_spelling (d : Parse c nt args ts) (value : Bool)
    (agree : supplied .NamedCaptureGroups args = false →
      bindArgs c (fun _ => false) args .NamedCaptureGroups = value) :
    ∃ d' : Parse c nt (args ++ [named value]) ts,
      root d' = root d ∧
      (RegExp.PatternGrammar.ordered d' ↔ RegExp.PatternGrammar.ordered d) := by
  have same : bindArgs c (fun _ => false) args =
      bindArgs c (fun _ => false) (args ++ [named value]) := by
    funext p
    rw [explicit_binding]
    split
    · rename_i h
      rcases h with ⟨rfl,absent⟩
      exact agree absent
    · rfl
  exact ⟨_,respell_root d same,respell_ordered d same⟩

private theorem grammarProfile (cfg : Config) :
    productions cfg = productions ⟨cfg.annexB,cfg.moduleGoal,cfg.strict,cfg.unicodePattern,false,0⟩ := by
  funext nt
  cases nt <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exhaust all 399 nonterminals, including optional references and
every combination of grammar-selection flags. Keep both occurrences
in NonemptyClassRangesNoDash distinct. -/
theorem omitted_arguments (cfg : Config) :
    omissions cfg = if cfg.annexB && !cfg.unicodePattern then browserOmissions else [] := by
  unfold omissions
  rw [grammarProfile cfg]
  cases cfg with
  | mk annex moduleFlag strict unicode named count =>
    change symbols.flatMap (omissionsAt (productions
      {annexB := annex, moduleGoal := moduleFlag, strict := strict, unicodePattern := unicode})) =
        if annex && !unicode then browserOmissions else []
    cases annex <;> cases moduleFlag <;> cases strict <;> cases unicode <;> decide +kernel

end Ecma262.Grammar.PatternParameters
