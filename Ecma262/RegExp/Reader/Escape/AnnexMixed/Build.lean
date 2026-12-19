module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Priority

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed
open Grammar PatternGrammar AnnexAudit.Priority
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

/-- Suffix-sensitive construction. The absence of quantifier starts
holds on the complete remaining input. Consequently even a different
split at an earlier atom cannot win by absorbing a quantifier. -/
def Builds (rhs : List Atom) (xs : Source) (nodes : List Node) : Prop :=
  ∀ ⦃body tail finish⦄ (next : Chart.D grammar env body tail finish), ordered next →
    Calm (spelling (input xs ++ tail)) →
    ∃ d : Chart.D grammar env (rhs ++ body) (input xs ++ tail) finish,
      ordered d ∧ d.forest = nodes ++ next.forest

abbrev prod (nt : NT) (xs : Source) (nodes : List Node) := Node.production nt (input xs) env nodes

abbrev Single (nt : NT) (args : List Argument) (xs : Source) (nodes : List Node) :=
  Builds [.call nt args] xs [prod nt xs nodes]

variable {nt : NT} {args : List Argument} {xs ys : Source} {ns ms : List Node} {bs cs : List Atom}

theorem Builds.plus (left : Builds bs xs ns) (right : Builds cs ys ms) :
    Builds (bs ++ cs) (xs ++ ys) (ns ++ ms) := by
  intro tail ts finish d ok calm
  rw [show input (xs ++ ys) = input xs ++ input ys from List.map_append,
    List.append_assoc] at calm ⊢
  have suffix : Calm (spelling (input ys ++ ts)) := by
    rw [spelling,List.flatMap_append,calm_append] at calm
    exact calm.2
  obtain ⟨y,h,e⟩ := right d ok suffix
  obtain ⟨x,f,g⟩ := left y h calm
  rw [List.append_assoc,List.append_assoc]
  exact ⟨x,f,by rw [g,e]⟩

theorem empty : Builds [] [] [] := by intro _ _ _ d ok _;exact ⟨d,ok,rfl⟩

theorem chars (ps : Source) : Builds [.chars (ps.map Fin.val)] ps [.terminal (input ps)] := by
  intro body tail finish d good _
  exact ⟨Derivation.chars (ps := ps) (ts := tail) rfl d,good,rfl⟩

def inactive (args : List Argument) := args.all fun a => match a with
  | .on _ => false
  | _ => true

theorem binding (off : inactive args) : bindArgs grammar env args = env := by
  funext p
  unfold bindArgs
  split
  · rename_i found
    have mem := List.mem_of_find?_eq_some found
    exact False.elim (Bool.noConfusion (List.all_eq_true.mp off _ mem))
  all_goals rfl

theorem rule (r : Rule) (mem : r ∈ productions grammar nt) (off : inactive args)
    (on : ∀ p b, (p,b) ∈ r.conditions → env p = b)
    (check : r.check.holds grammar (spelling (input xs)) = true)
    (order : ∀ tail, Calm (spelling (input xs ++ tail)) →
      firstMatch grammar (productions grammar) env nt (input xs ++ tail) r)
    (sub : Builds r.rhs xs ns) : Single nt args xs ns := by
  intro body tail finish d ok calm
  obtain ⟨inside,yes,tree⟩ := sub (Derivation.done (ts := tail)) True.intro calm
  simp only [Derivation.forest,List.append_nil] at tree
  have adjusted : ∃ inner : Chart.D grammar (bindArgs grammar env args) r.rhs (input xs ++ tail) tail,
      ordered inner ∧ inner.forest = ns := by
    rw [binding off,← List.append_nil r.rhs]
    exact ⟨inside,yes,tree⟩
  obtain ⟨inner,valid,shown⟩ := adjusted
  refine ⟨.call (part := input xs) (ts := tail) mem (by rw [binding off];exact on) inner check d,?_,?_⟩
  · refine ⟨?_,valid,ok⟩;rw [binding off];exact order _ calm
  · simp only [Derivation.forest,shown,binding off]; rfl

theorem plainRule (rhs : List Atom) (mem : ⟨[],rhs,.always⟩ ∈ productions grammar nt)
    (off : inactive args) (free : orderedChoice grammar nt = false)
    (sub : Builds rhs xs ns) : Single nt args xs ns :=
  rule ⟨[],rhs,.always⟩ mem off (by simp) rfl (fun _ _ bad => Bool.noConfusion (free.symm.trans bad)) sub

theorem ranked (i : Nat) (r : Rule) (mem : r ∈ productions grammar nt)
    (off : inactive args) (on : ∀ p b, (p,b) ∈ r.conditions → env p = b)
    (check : r.check.holds grammar (spelling (input xs)) = true)
    (split : productions grammar nt = (productions grammar nt).take i ++ r ::
      (productions grammar nt).drop (i+1))
    (absent : ((productions grammar nt).take i).all (blocked (xs.map Fin.val)))
    (sub : Builds r.rhs xs ns) : Single nt args xs ns :=
  rule r mem off on check (fun _ calm => priority i calm split absent) sub

theorem source (p : CodePoint) : Single .SourceCharacter [] [p] [.terminal (input [p])] := by
  apply plainRule [.char .any] (.head _) rfl rfl
  intro body tail finish d good _
  exact ⟨.char (p := p) rfl d,good,rfl⟩

theorem off {p : Param} : ∀ q b, (q,b) ∈ [(p,false)] → env q = b := by
  rintro _ _ h
  obtain ⟨⟩ := List.mem_singleton.mp h
  rfl

theorem noConditions : ∀ q b, (q,b) ∈ ([] : List (Param × Bool)) → env q = b := by simp

end Ecma262.RegExp.Reader.Respell.AnnexMixed
