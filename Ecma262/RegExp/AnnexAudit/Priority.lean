module

public import Ecma262.RegExp.Static

@[expose] public section

namespace Ecma262.RegExp.AnnexAudit.Priority
open Grammar PatternGrammar
abbrev Word := List Nat
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def cfg := config true false false 1

/-- Necessary prefixes for distinguishing competing Annex B productions.
An unrestricted symbol admits even the empty prefix. -/
def initial : NT → List Word
  | .Assertion => [[94],[36],[92,98],[92,66],[40,63]]
  | .QuantifiableAssertion => [[40,63,61],[40,63,33]]
  | .Quantifier | .QuantifierPrefix => [[42],[43],[63],[123]]
  | .InvalidBracedQuantifier => [[123]]
  | .CharacterClass => [[91]]
  | _ => [[]]

def heads : Atom → List Word
  | .chars s => [s]
  | .call nt _ => initial nt
  | _ => [[]]

def leading : List Atom → List Word
  | [] => [[]]
  | a::_ => heads a

def allows (words : List Word) (xs : Word) := words.any (·.isPrefixOf xs)

theorem check_rules (nt : NT) : (initial nt == [[]] ||
    (productions cfg nt).all (fun r => (leading r.rhs).all (allows (initial nt)))) := by
  cases nt <;> rfl

theorem allows_iff : allows words xs ↔ ∃ ys ∈ words, ys <+: xs := by
  simp [allows]

theorem allows_append (h : allows words xs) (ys : Word) : allows words (xs ++ ys) := by
  obtain ⟨w,mem,p⟩ := allows_iff.mp h
  exact allows_iff.mpr ⟨w,mem,p.trans (List.prefix_append ..)⟩

theorem close (rule : r ∈ productions cfg nt) (h : allows (leading r.rhs) w) :
    allows (initial nt) w := by
  rcases Bool.or_eq_true_iff.mp (check_rules nt) with free | checks
  · rw [beq_iff_eq.mp free]; exact allows_iff.mpr ⟨[],.head _,List.nil_prefix⟩
  obtain ⟨v,mv,pv⟩ := allows_iff.mp h
  obtain ⟨u,mu,pu⟩ := allows_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checks r rule) v mv)
  exact allows_iff.mpr ⟨u,mu,pu.trans pv⟩

theorem spelled (ps : Source) : spelling (input ps) = ps.map Fin.val := Grammar.spelling_of_input ps

theorem split_source (d : Derivation cfg (productions cfg) env body (part ++ rest) rest) :
    allows (leading body) (spelling part) := by
  generalize eq : part ++ rest = src at d
  induction d generalizing part with
  | @chars _ _ _ _ _ ps word next ih =>
    obtain ⟨tail,rfl⟩ := next.suffix
    rw [← List.append_assoc] at eq
    have same := List.append_cancel_right eq
    subst part
    simp only [spelling,List.flatMap_append]
    apply allows_append (xs := spelling (input ps)) (ys := spelling tail)
    simp [leading,heads,spelled,word,allows]
  | @call nt r _ _ chunk _ _ _ rule _ _ _ next ih _ =>
    obtain ⟨tail,rfl⟩ := next.suffix
    rw [← List.append_assoc] at eq
    have same := List.append_cancel_right eq
    subst part
    simpa only [spelling,List.flatMap_append,leading,heads] using allows_append (close rule (ih (part := chunk) rfl)) (spelling tail)
  | _ => exact allows_iff.mpr ⟨[],.head _,List.nil_prefix⟩

/-- Split only at the first symbol and keep the next symbol's prefix.
For Term this checks for a possible following quantifier on *every*
split, including ones that would consume less than the chosen term. -/
def two (s : Word) (a : Atom) (as : List Atom) :=
    (List.range (s.length+1)).any fun i =>
      allows (heads a) (s.take i) && allows (leading as) (s.drop i)

def feasible (s : Word) : List Atom → Bool
  | .chars ps :: as => two s (.chars ps) as
  | .call nt args :: as => two s (.call nt args) as
  | _ => true

theorem feasible_split (h : allows (heads a) xs) (k : allows (leading as) ys) :
    two (xs ++ ys) a as := by
  refine List.any_eq_true.mpr ⟨xs.length,List.mem_range.mpr (by simp; omega),?_⟩
  rw [List.take_left,List.drop_left]
  exact Bool.and_eq_true_iff.mpr ⟨h,k⟩

theorem leading_source (d : Derivation cfg (productions cfg) env body src rest) :
    allows (leading body) (spelling src) := by
  obtain ⟨part,rfl⟩ := d.suffix
  simpa only [spelling,List.flatMap_append] using allows_append (split_source d) (spelling rest)

theorem prior_possible (d : Derivation cfg (productions cfg) env body src rest) :
    feasible (spelling src) body := by
  cases d with
  | done => rfl
  | @call nt r _ args part ts _ _ mem _ sub _ next =>
    simpa only [spelling,List.flatMap_append,feasible] using
      feasible_split (a := .call nt args) (close mem (split_source sub)) (leading_source next)
  | @chars text _ body ts _ ps eq next =>
    simp only [spelling,List.flatMap_append]
    exact feasible_split (a := .chars text) (as := body) (xs := spelling (input ps)) (ys := spelling ts)
      (by simp [heads,allows,spelled,eq]) (leading_source next)
  | _ => rfl

def absent (s : Word) (r : Rule) :=
  r.conditions.contains (.UnicodeMode,true) || !feasible s r.rhs

theorem excluded (env : Env) (bmp : env .UnicodeMode = false)
    (source : Grammar.Stream) (r : Rule) (h : absent (spelling source) r) :
    ¬matchesRule cfg (productions cfg) env source r := by
  rintro ⟨enabled,_,_,_,_,⟨d⟩⟩
  rcases Bool.or_eq_true_iff.mp h with flag | no
  · have wrong := enabled _ _ (List.contains_iff_mem.mp flag)
    rw [bmp] at wrong
    contradiction
  · have possible := prior_possible d
    simp [possible] at no

theorem certify (i : Nat) {env : Env} {nt : NT} {source : Grammar.Stream}
    {r : Rule} (bmp : env .UnicodeMode = false)
    (split : productions cfg nt = (productions cfg nt).take i ++ r :: (productions cfg nt).drop (i+1))
    (prior : ((productions cfg nt).take i).all (absent (spelling source))) :
    firstMatch cfg (productions cfg) env nt source r := by
  intro _
  exact ⟨_,_,split,fun q h => excluded _ bmp _ q (List.all_eq_true.mp prior _ h)⟩

end Ecma262.RegExp.AnnexAudit.Priority
