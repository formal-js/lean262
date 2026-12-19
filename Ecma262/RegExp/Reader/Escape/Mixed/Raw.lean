module

public import Ecma262.RegExp.Reader.Escape.Mixed.Display

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed.Inverse
open Grammar PatternGrammar Context
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def Safe (ts : Grammar.Stream) := ∀ p ∈ spelling ts, Simple p
def pts (ts : Grammar.Stream) := ts.flatMap Token.text

theorem spelling_pts (ts : Grammar.Stream) : spelling ts = (pts ts).map Fin.val := by
  simp [spelling,pts,List.map_flatMap]

theorem pts_input (ps : Source) : pts (input ps) = ps := Chart.Verify.flat_input ps

theorem safe_append (ts us : Grammar.Stream) : Safe (ts ++ us) ↔ Safe ts ∧ Safe us := by
  simp only [Safe,spelling,List.flatMap_append,List.forall_mem_append]

def Fact (k : Context) (nt : NT) (ts : Grammar.Stream) (ρ : Env) (cs : List Node) : Prop :=
  let n := Node.production nt ts ρ cs
  match nt with
  | .SourceCharacter => ∃ p, ts = input [p] ∧ cs = [.terminal ts]
  | .PatternCharacter => ∃ p e, ts = input [p] ∧ cs = [.production .SourceCharacter ts e [.terminal ts]] ∧
      [p.val] ∉ SyntaxCharacter
  | .Atom | .Assertion => ∃ p, ts = input [p] ∧
      ∀ e, Represents k (.production .Term ts e [n]) (operand p)
  | .Term => ∃ p, ts = input [p] ∧ Represents k n (operand p)
  | .Alternative | .Disjunction | .Pattern => Represents k n (sequence (pts ts))
  | .QuantifierPrefix | .Quantifier | .CharacterClass => False
  | _ => True

def Raw (k : Context) : Node → Prop
  | .production nt ts ρ cs => Fact k nt ts ρ cs
  | _ => True

def allowed : Atom → Bool
  | .chars xs => xs.all (fun x => ![92,42,43,63,40,41,91,93,123,125,124].contains x)
  | .call nt _ => match nt with
    | .CharacterClass | .QuantifierPrefix | .Quantifier => false
    | _ => true
  | _ => true

variable {k : Context} {c : Config} {ρ : Env} {ts rest : Grammar.Stream} {rhs : List Atom}
  {nt : NT} {args : List Argument}

theorem call_allowed {children} (h : Raw k (.production nt ts ρ children)) :
    allowed (.call nt args) = true := by
  rw [allowed]
  all_goals rintro rfl; exact h

theorem permitted (d : Chart.D c ρ rhs ts rest)
    (safe : Safe (d.forest.flatMap Node.span)) (ih : ∀ n ∈ d.forest, Raw k n) :
    rhs.all allowed = true := by
  induction d with
  | done => rfl
  | noLT _ _ rec | look _ _ rec => exact rec safe ih
  | skip _ rec => exact rec safe ih
  | take _ rec => exact (Bool.and_eq_true_iff.mp (rec safe ih)).2
  | chars eq _ rec =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,safe_append] at safe ih
    refine Bool.and_eq_true_iff.mpr ⟨?_,rec safe.2 (fun n mem => ih n (.tail _ mem))⟩
    have h := safe.1
    rw [Safe,spelling_pts,pts_input,eq] at h
    simp only [allowed,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
    exact fun p mem bad => h p mem (List.contains_iff_mem.mp bad)
  | char _ _ rec | word _ _ rec | token _ _ _ rec =>
    simp only [Derivation.forest,List.flatMap_cons,safe_append] at safe ih
    exact rec safe.2 (fun n mem => ih n (.tail _ mem))
  | call _ _ _ _ _ _ rec =>
    simp only [Derivation.forest,List.flatMap_cons,safe_append] at safe ih
    exact Bool.and_eq_true_iff.mpr
      ⟨call_allowed (ih _ (.head _)),rec safe.2 (fun n mem => ih n (.tail _ mem))⟩

theorem one (d : Chart.D c ρ [.call nt args] ts rest) :
    ∃ part e children, d.forest = [.production nt part e children] := by
  cases d with
  | call _ _ _ _ next => cases next; exact ⟨_,_,_,rfl⟩

theorem two {m b} (d : Chart.D c ρ [.call nt args,.call m b] ts rest) :
    ∃ x e cs y f ds, d.forest = [.production nt x e cs,.production m y f ds] := by
  cases d with
  | call _ _ _ _ next =>
    obtain ⟨_,_,_,eq⟩ := one next
    simp only [Derivation.forest,eq]
    exact ⟨_,_,_,_,_,_,rfl⟩

theorem source (d : Chart.D c ρ [.char .any] ts rest) :
    ∃ p, d.forest = [.terminal (input [p])] := by
  cases d with
  | char _ next => cases next; exact ⟨_,rfl⟩

theorem terminal (p : CodePoint) (d : Chart.D c ρ [.chars [p.val]] ts rest) :
    d.forest = [.terminal (input [p])] := by
  cases d with
  | chars h next =>
    cases next
    rename_i ps
    rcases ps with _|⟨q,_|⟨r,rs⟩⟩ <;> simp at h
    cases (show q = p from Fin.ext h);rfl

theorem empty (d : Chart.D c ρ [] ts rest) : d.forest = [] := by cases d; rfl

end Ecma262.RegExp.Reader.Respell.Mixed.Inverse
