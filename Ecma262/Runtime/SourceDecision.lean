module

public import Ecma262.Runtime.SourceAgreement.Trees
public import Ecma262.Runtime.SourceDecision.Static

@[expose] public section

namespace Ecma262.Runtime.SourceDecision
open Grammar SourceCode Conformance SourceRejection Chart.Total

variable {entry : Entry} {f : Features} {src : Source}

abbrev Search (entry : Entry) (f : Features) (src : Source) :=
  Resolver (entry.config f) entry.goal [] src

def search (entry : Entry) (f : Features) (src : Source) (budget : Nat) : Search entry f src :=
  Chart.resolveSource _ _ _ (by cases entry <;> rfl) src budget

/-- Positive evidence includes the accepted tree. A negative answer
quantifies over every complete derivation, including alternative covers. -/
def accepts (read : Search entry f src) (budget : Nat) :
    Answer (Accepted entry f src) :=
  match read (passes entry f budget) with
  | .yes t ok => .yes t ((passes_iff ..).mp ok)
  | .no no => .no fun t ok => no t ((passes_iff ..).mpr ok)

def totalAccepted (entry : Entry) (f : Features) (src : Source) (budget := 200000) :=
  accepts (entry := entry) (f := f) (search entry f src budget) budget

def WellTranslated (entry : Entry) (f : Features) (src : Source)
    (compile : Node → Except ε α) : Prop :=
  ∀ {t}, Accepted entry f src t → ∃ code, compile t = .ok code

def Conditions (entry : Entry) (f : Features) (src : Source)
    (compile : Node → Except ε α) : Prop :=
  Agreement entry f src ∧ WellTranslated entry f src compile

theorem ok_iff (x : Except ε α) : x.isOk = true ↔ ∃ body, x = .ok body := by
  cases x <;> simp [Except.isOk,Except.toBool]

/-- An untranslatable accepted tree and a conflicting early error are
different failures. Neither is treated as a grammar rejection. -/
inductive Result (entry : Entry) (f : Features) (src : Source)
    (compile : Node → Except ε α) where
  | verified (t : Node) (accepted : Accepted entry f src t) (ok : Conditions entry f src compile)
  | rejectedSource (no : ∀ t, ¬Accepted entry f src t) (bad : rejected entry f src)
  | unresolved (t : Node) (parsed : ASI.RefinedText (entry.config f) entry.goal [] src t)
      (no : ∀ u, ¬Accepted entry f src u) (noError : ¬rejected entry f src)
  | conflict (t u : Node) (good : Accepted entry f src t)
      (parsed : ASI.RefinedText (entry.config f) entry.goal [] src u)
      (bad : check entry f u = .error .syntaxError ∨
        ∃ l ∈ regularExpressions u, RegExp.literalEarlyError f.annexB l)
  | gap (t : Node) (good : Accepted entry f src t)
      (bad : ¬∃ body, compile t = .ok body)

/-- Lack of an accepted tree does not imply a SyntaxError. In particular,
a specification operation may require a String outside the value domain. -/
def declined (entry : Entry) (f : Features) (src : Source) (compile : Node → Except ε α)
    (budget : Nat) (read : Search entry f src) (no : ∀ t, ¬Accepted entry f src t) :
    Result entry f src compile :=
  match unfiltered read with
  | .no missing => .rejectedSource no (by
      rcases rejection_iff_no_refined_tree.mpr (fun ⟨t,ok⟩ => missing t ok) with h|h
      · exact .inl h
      · exact .inr (.inl h))
  | .yes t parsed =>
    match read (fails entry f budget) with
    | .yes u bad => .rejectedSource no
        (.inr (.inr (.inr ⟨u,bad.1,(fails_iff ..).mp bad.2⟩)))
    | .no missing => .unresolved t parsed no (by
        rintro (h|h|h|⟨u,p,err⟩)
        · exact parsed.derivation.excludes_failure h
        · exact parsed.excludes_supplemental h
        · exact parsed.derivation.excludes_rejection h
        · exact missing u ⟨p,(fails_iff ..).mpr err⟩)

/-- Share a single list across queries about agreement, early errors
and translation. No query needs to repeat lexical or grammar search. -/
def prepared (entry : Entry) (f : Features) (src : Source) (budget : Nat) :
    Search entry f src :=
  let trees := SourceAgreement.alternatives entry f src budget
  fun test =>
    match found : trees.val.find? test with
    | some t => .yes t ⟨(trees.property t).mp (List.mem_of_find?_eq_some found),
        List.find?_some found⟩
    | none => .no (fun t ok => by
        have bad := List.find?_eq_none.mp found t ((trees.property t).mpr ok.1)
        simp [ok.2] at bad)

def inspect (entry : Entry) (f : Features) (src : Source)
    (compile : Node → Except ε α) (budget := 200000) : Result entry f src compile :=
  let read := prepared entry f src budget
  match accepts (entry := entry) (f := f) read budget with
  | .no no => declined entry f src compile budget read no
  | .yes t good =>
    match read (fails entry f budget) with
    | .yes u bad => .conflict t u good bad.1 ((fails_iff ..).mp bad.2)
    | .no agree =>
      match read (fun u => passes entry f budget u && !(compile u).isOk) with
      | .yes u gap => .gap u ((passes_iff ..).mp ⟨gap.1,(Bool.and_eq_true_iff.mp gap.2).1⟩)
          (fun ok => by
            have err := (Bool.and_eq_true_iff.mp gap.2).2
            simp [(ok_iff _).mpr ok] at err)
      | .no complete => .verified t good (by
          constructor
          · intro x y _ parsed
            have no := fun h => agree y ⟨parsed,(fails_iff ..).mpr h⟩
            exact ⟨fun err => no (.inl err),fun l mem err => no (.inr ⟨l,mem,err⟩)⟩
          · intro x ok
            obtain ⟨parsed,pass⟩ := (passes_iff entry f budget src x).mpr ok
            apply (ok_iff _).mp
            cases eq : (compile x).isOk
            · exact False.elim (complete x ⟨parsed,by simp [pass,eq]⟩)
            · rfl)

def Result.decide {compile : Node → Except ε α} (result : Result entry f src compile) :
    Decidable (Conditions entry f src compile) :=
  match result with
  | .verified _ _ ok => .isTrue ok
  | .unresolved _ _ no _ | .rejectedSource no _ => .isTrue (by
      constructor
      · intro t u ok; exact False.elim (no t ok)
      · intro t ok; exact False.elim (no t ok))
  | .conflict _ _ ok parsed bad => .isFalse (by
      intro conditions
      obtain ⟨e,l⟩ := conditions.1 ok parsed
      rcases bad with h|⟨n,m,h⟩
      · exact e h
      · exact l n m h)
  | .gap _ ok bad => .isFalse fun conditions => bad (conditions.2 ok)

def scripts (p : Profile) :=
  ScriptSyntax.translatedScript p.realm p.opts {annexB := p.realm.browser}

def modules (p : Profile) := fun t => ModuleBody.compile p.realm t p.opts

def Both (p : Profile) (src : Source) :=
  Conditions .script p.features src (scripts p) ∧ Conditions .module p.features src (modules p)

def decideBoth (p : Profile) (src : Source) (budget := 200000) : Decidable (Both p src) :=
  match (inspect .script p.features src (scripts p) budget).decide with
  | .isFalse bad => .isFalse fun ok => bad ok.1
  | .isTrue left =>
    match (inspect .module p.features src (modules p) budget).decide with
    | .isFalse bad => .isFalse fun ok => bad ok.2
    | .isTrue right => .isTrue ⟨left,right⟩

theorem coverage_iff (p : Profile) : Coverage p ↔ ∀ src, Both p src := by
  constructor
  · intro h src
    exact ⟨⟨h.scriptAgreement src,fun ok => h.scripts ok⟩,
      h.moduleAgreement src,fun ok => h.modules ok⟩
  · intro h
    exact ⟨fun s => (h s).1.1,fun s => (h s).2.1,
      fun {s _} ok => (h s).1.2 ok,fun {s _} ok => (h s).2.2 ok⟩

end Ecma262.Runtime.SourceDecision
