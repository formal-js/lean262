module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Binding

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Layouts Nesting Chains

def idView (c : Config) (env : Env) (b : Stream) :=
  part c env .BindingIdentifier Holes.args b

def declared (c : Config) (env : Env) (pre : Stream) (op : Token) :=
  [part c env .ForDeclaration (usingArg (decide (spellingOf op = ofWord))) pre]

def Delim (op : Token) := spellingOf op = inWord ∨ spellingOf op = ofWord

theorem opYes (eq : spellingOf op = opWord mode) : Delim op := by
  cases mode
  · exact .inl eq
  · exact .inr eq

theorem opUnique (eq : spellingOf op = opWord mode) :
    decide (spellingOf op = ofWord) = mode := by
  rw [eq]
  cases mode <;> decide

theorem opNe (p : Delim t) (h : spellingOf t = [61]) : False := by
  rcases p with e|e <;> rw [h] at e <;> contradiction

theorem initial (p : Licensed c .Initializer env ts rest xs) :
    ∃ t tail, ts = t :: tail ∧ spellingOf t = [61] := by
  obtain ⟨_,m,f⟩ := layout rfl p
  change _ ∈ [[Atom.word [61],.call .AssignmentExpression Operators.Select.args]] at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,e,_⟩ := Holes.stripWord f
  rw [←p.span]
  exact ⟨_,_,rfl,e⟩

inductive Variable (c : Config) (env : Env) : Stream → Token → View → Prop
  | bare (unit : UnitSpan b) (op : Delim t) :
      Variable c env b t [part c env .ForBinding bindPattern b]
  | annex (unit : UnitSpan b) (start : ∃ a rest, init = a :: rest ∧ spellingOf a = [61])
      (scan : NoIn.Clear init) (op : spellingOf t = inWord) :
      Variable c env (b ++ init) t [idView c env b,part c env .Initializer noIn init]

theorem Variable.unique (p : Variable c env ts t x) (q : Variable c env us u y)
    (eq : ts ++ t :: rest = us ++ u :: tail) : ts = us ∧ x = y := by
  cases p with
  | bare a k =>
    cases q with
    | bare b _ => cases a.unique b eq;exact ⟨rfl,rfl⟩
    | annex b start _ _ =>
      rw [List.append_assoc] at eq
      cases a.unique b eq
      obtain ⟨_,_,rfl,h⟩ := start
      cases (List.cons.inj (List.append_cancel_left eq)).1
      exact (opNe k h).elim
  | annex a start p h =>
    rw [List.append_assoc] at eq
    cases q with
    | bare b k =>
      cases a.unique b eq
      obtain ⟨_,_,rfl,w⟩ := start
      cases (List.cons.inj (List.append_cancel_left eq)).1
      exact (opNe k w).elim
    | annex b _ q k =>
      rw [List.append_assoc] at eq
      cases a.unique b eq
      cases p.unique q h k (List.append_cancel_left eq)
      exact ⟨rfl,rfl⟩

inductive Head (c : Config) (env : Env) : Stream → Token → Stream → View → Prop
  | lhs (p : Side c env pre op tail) :
      Head c env pre op tail [part c env .LeftHandSideExpression Holes.args pre]
  | decl (p : Decl (env .Await) pre) :
      Head c env pre op tail (declared c env pre op)
  | var (w : spellingOf t = varWord) (p : Variable c env pre op v) :
      Head c env (t :: pre) op tail (word :: v)

theorem Head.unique (p : Head c env ts t rest x) (q : Head c env us u tail y)
    (eq : ts ++ t :: rest = us ++ u :: tail) : ts = us ∧ x = y := by
  cases p with
  | lhs a =>
    cases q with
    | lhs b => cases a.unique b eq;exact ⟨rfl,rfl⟩
    | decl b => exact (a.noDecl b eq).elim
    | var k _ => exact (a.noVar k eq).elim
  | decl a =>
    cases q with
    | lhs b => exact (b.noDecl a eq.symm).elim
    | decl b =>
      cases a.unique b eq
      cases (List.cons.inj (List.append_cancel_left eq)).1
      exact ⟨rfl,rfl⟩
    | var k _ => exact (a.noVar k eq).elim
  | var k a =>
    cases q with
    | lhs b => exact (b.noVar k eq.symm).elim
    | decl b => exact (b.noVar k eq.symm).elim
    | var _ b =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := a.unique b e
      exact ⟨rfl,rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
