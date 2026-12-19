module

public import Ecma262.RegExp.AnnexAudit.Priority
public import Ecma262.RegExp.Reader.Escape.Mixed

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed
open Grammar PatternGrammar AnnexAudit.Priority

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The first BMP pass, with zero captures and named groups disabled.
CaptureCount matters for the decimal escape alternative. -/
abbrev grammar := config true false false 0
abbrev env : Env := fun _ => false
abbrev goal := arguments false false false
abbrev pass := Mixed.Context.pass
abbrev named := [Argument.pass .NamedCaptureGroups]
abbrev assertArgs := [Argument.off .UnicodeMode,.off .UnicodeSetsMode,.pass .NamedCaptureGroups]
abbrev atomArgs := [Argument.off .UnicodeMode,.pass .NamedCaptureGroups]
abbrev charArgs := [Argument.pass .UnicodeMode,.pass .NamedCaptureGroups]
abbrev single := [Argument.pass .UnicodeMode]

/-- Extend the audit's mandatory prefixes to discriminate the alternatives
for AtomEscape, CharacterEscape and IdentityEscape. -/
def start : NT → List Word
  | .DecimalEscape | .NonZeroDigit => [[49],[50],[51],[52],[53],[54],[55],[56],[57]]
  | .LegacyOctalEscapeSequence | .OctalDigit | .NonZeroOctalDigit
  | .ZeroToThree | .FourToSeven => [[48],[49],[50],[51],[52],[53],[54],[55]]
  | .HexEscapeSequence => [[120]]
  | .RegExpUnicodeEscapeSequence => [[117]]
  | .ControlEscape => [[102],[110],[114],[116],[118]]
  | .CharacterClassEscape => [[100],[68],[115],[83],[119],[87],[112],[80]]
  | nt => initial nt

def starts : List Atom → List Word
  | .call nt _ :: _ => start nt
  | .chars s :: _ => [s]
  | _ => [[]]

theorem audited (nt : NT) : (start nt == [[]] ||
    (productions grammar nt).all (fun r => (starts r.rhs).all (allows (start nt)))) := by
  cases nt <;> rfl

theorem covers {nt : NT} {r : Rule} {s : Word} (rule : r ∈ productions grammar nt)
    (h : allows (starts r.rhs) s) : allows (start nt) s := by
  rcases Bool.or_eq_true_iff.mp (audited nt) with free|checked
  · rw [beq_iff_eq.mp free]; exact allows_iff.mpr ⟨[],.head _,List.nil_prefix⟩
  obtain ⟨v,mv,pv⟩ := allows_iff.mp h
  obtain ⟨u,mu,pu⟩ := allows_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checked r rule) v mv)
  exact allows_iff.mpr ⟨u,mu,pu.trans pv⟩

variable {ρ : Env} {ts rest : Grammar.Stream} {rhs : List Atom} {nt : NT}

theorem consumed (d : Chart.D grammar ρ rhs ts rest) :
    allows (starts rhs) (spelling (d.forest.flatMap Node.span)) := by
  induction d with
  | chars eq next ih =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    apply allows_append
    exact allows_iff.mpr ⟨_,.head _,((spelled _).trans eq) ▸ List.prefix_refl _⟩
  | call mem _ sub _ _ ih _ =>
    have ok := covers mem ih
    rw [List.append_cancel_right sub.forest_span] at ok
    simp only [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    exact allows_append ok _
  | _ => exact allows_iff.mpr ⟨[],.head _,List.nil_prefix⟩

theorem begins (d : Chart.D grammar ρ rhs ts rest) :
    allows (starts rhs) (spelling ts) := by
  have eq := congrArg spelling d.forest_span
  rw [←eq,spelling,List.flatMap_append]
  exact allows_append (consumed d) _

def Calm (s : Word) : Prop := ∀ x ∈ s, x ∉ [42,43,63,123]

theorem calm_append (a b : Word) : Calm (a ++ b) ↔ Calm a ∧ Calm b := by
  simp only [Calm,List.forall_mem_append]

theorem no_quantifier {a b} (d : Chart.D grammar ρ [.call nt a,.call .Quantifier b] ts rest)
    (calm : Calm (spelling ts)) : False := by
  cases d with
  | @call _ _ _ _ part tail _ _ _ _ _ _ next =>
    have ok : Calm (spelling tail) := by
      rw [spelling,List.flatMap_append,calm_append] at calm
      exact calm.2
    obtain ⟨s,mem,ys,eq⟩ := allows_iff.mp (begins next)
    change s ∈ [[42],[43],[63],[123]] at mem
    rw [←eq] at ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    all_goals exact ok _ (.head _) (by decide)

def clash (xs ys : Word) := !(xs.isPrefixOf ys || ys.isPrefixOf xs)

theorem compare_prefix {a b tail : Word} (h : clash a b) (pre : b <+: a ++ tail) : False := by
  have same : a <+: a ++ tail := List.prefix_append ..
  have no : ¬(a <+: b ∨ b <+: a) := by
    intro cmp
    have pos : (a.isPrefixOf b || b.isPrefixOf a) = true := by simpa using cmp
    simp [clash,pos] at h
  exact no (List.prefix_or_prefix_of_prefix same pre)

def quantified : List Atom → Bool
  | [.call _ _,.call .Quantifier _] => true
  | _ => false

def blocked (known : Word) (r : Rule) : Bool :=
  r.conditions.contains (.UnicodeMode,true) || quantified r.rhs || (starts r.rhs).all (clash known)

theorem obstruct {xs : Source} {tail : Grammar.Stream} {r : Rule}
    (calm : Calm (spelling (input xs ++ tail))) (bad : blocked (xs.map Fin.val) r) :
    ¬matchesRule grammar (productions grammar) env (input xs ++ tail) r := by
  rintro ⟨on,_,_,_,_,⟨d⟩⟩
  rcases Bool.or_eq_true_iff.mp bad with a|h
  · rcases Bool.or_eq_true_iff.mp a with a|q
    · exact Bool.noConfusion (on _ _ (List.contains_iff_mem.mp a))
    · have no {rhs rest} (yes : quantified rhs) (sub : Chart.D grammar env rhs (input xs ++ tail) rest) :
          False := by
        unfold quantified at yes
        split at yes
        · exact no_quantifier sub calm
        · contradiction
      exact no q d
  · obtain ⟨w,m,p⟩ := allows_iff.mp (begins d)
    have eq : spelling (input xs ++ tail) = xs.map Fin.val ++ spelling tail := by
      simp only [spelling,List.flatMap_append];exact congrArg (· ++ spelling tail) (spelled xs)
    rw [eq] at p
    exact compare_prefix (List.all_eq_true.mp h w m) p

theorem priority {xs : Source} {tail : Grammar.Stream} {r : Rule}
    (i : Nat) (calm : Calm (spelling (input xs ++ tail)))
    (split : productions grammar nt = (productions grammar nt).take i ++ r ::
      (productions grammar nt).drop (i+1))
    (absent : ((productions grammar nt).take i).all (blocked (xs.map Fin.val))) :
    firstMatch grammar (productions grammar) env nt (input xs ++ tail) r := by
  intro _
  exact ⟨_,_,split,fun rule mem => obstruct calm (List.all_eq_true.mp absent rule mem)⟩

end Ecma262.RegExp.Reader.Respell.AnnexMixed
