module

public import Ecma262.ValueDomain.DateAudit.Offset.Terminals

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Offset
open Grammar Grammar.StringNumeric

inductive Tail where
  | hours
  | minutes (extended : Bool) (m : List Nat)
  | seconds (extended : Bool) (m sec frac : List Nat)

def sep (e : Bool) : List Nat := if e then [58] else []

def Tail.render : Tail → List Nat
  | .hours => []
  | .minutes e m => sep e ++ m
  | .seconds e m s f => sep e ++ m ++ sep e ++ s ++ f

def Tail.valid : Tail → Prop
  | .hours => True
  | .minutes _ m => Pair 60 m
  | .seconds _ m s f => Pair 60 m ∧ Pair 60 s ∧ (f = [] ∨ Fraction f)

def tailFrom (e : Bool) : List Node → Option Tail
  | [_,m] => some (.minutes e m.text)
  | [_,m,_,s] => some (.seconds e m.text s.text [])
  | [_,m,_,s,f] => some (.seconds e m.text s.text f.text)
  | _ => none

def param (e : Bool) : List Argument := if e then [.on .Extended] else [.off .Extended]
def context (e : Bool) := bindArgs {} off (param e)
def separator := Atom.call .TimeSeparator [.pass .Extended]

theorem passed (e : Bool) : bindArgs {} (context e) [.pass .Extended] .Extended = e := by
  cases e <;> rfl

def Seen (e : Bool) (atoms : List Atom) (ns : List Node) : Prop :=
  ∃ start finish, ∃ d : Derivation {} (productions {}) (context e) atoms start finish, d.forest = ns

theorem Seen.next (h : Seen e (.call nt [] :: rest) ns) :
    ∃ child tail, ns = child :: tail ∧ Child nt child ∧ Seen e rest tail := by
  obtain ⟨_,_,d,rfl⟩ := h
  cases d with
  | call rule enabled sub checked next =>
    have span : sub.forest.flatMap Node.span = _ := List.append_cancel_right sub.forest_span
    have eq : bindArgs {} (context e) [] = off := by funext; rfl
    refine ⟨_,_,rfl,⟨_,rule,?_,sub.forest,?_,?_⟩,⟨_,_,next,rfl⟩⟩
    · unfold Active
      rwa [eq] at enabled
    · unfold treeOf
      rw [span]
      exact congrArg (fun env => Node.production nt _ env sub.forest) eq
    exact Observed.ofEnv eq sub

theorem Seen.done (h : Seen e [] ns) : ns = [] := by
  obtain ⟨_,_,d,rfl⟩ := h
  cases d
  rfl

theorem Seen.frac (h : Seen e [.opt (.call .TemporalDecimalFraction [])] ns) :
    ns = [] ∨ ∃ f, ns = [f] ∧ Fraction f.text := by
  obtain ⟨_,_,d,rfl⟩ := h
  cases d with
  | skip next => cases next;exact .inl rfl
  | take next =>
    have ok : Seen e [.call .TemporalDecimalFraction []] next.forest := ⟨_,_,next,rfl⟩
    obtain ⟨child,tail,eq,h,t⟩ := ok.next
    exact .inr ⟨child,by rw [t.done] at eq;exact eq,fraction_sound h⟩

theorem literal {ρ : Env} (d : Derivation {} (productions {}) ρ [.chars xs] ts rest) :
    spelling (d.forest.flatMap Node.span) = xs := by
  cases d with
  | chars h tail =>
    cases tail
    simpa [Derivation.forest,Node.span,spell_input] using h

theorem empty {ρ : Env} (d : Derivation {} (productions {}) ρ [] ts rest) :
    spelling (d.forest.flatMap Node.span) = [] := by
  cases d
  rfl

theorem Seen.sep (h : Seen e (separator :: rest) ns) :
    ∃ child tail, ns = child :: tail ∧ child.text = Offset.sep e ∧ Seen e rest tail := by
  obtain ⟨_,_,d,rfl⟩ := h
  cases d with
  | @call _ r _ _ part ts _ _ rule enabled sub checked next =>
    refine ⟨_,_,rfl,?_,⟨_,_,next,rfl⟩⟩
    change spelling part = _
    have span : sub.forest.flatMap Node.span = part := List.append_cancel_right sub.forest_span
    rw [← span]
    change r ∈ rulesTimeSeparator at rule
    simp only [rulesTimeSeparator,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    · have eq := enabled .Extended true (by simp)
      rw [passed] at eq
      subst e
      exact literal sub
    · have eq := enabled .Extended false (by simp)
      rw [passed] at eq
      subst e
      exact empty sub

def extended : Node → Bool
  | .production _ _ ρ _ => ρ .Extended
  | _ => false

theorem sub_sound (e : Bool) (ok : Observed [.call .HourSubcomponents (param e)] ns) :
    ∃ child tail, ns = [child] ∧ extended child = e ∧ tailFrom e child.children = some tail ∧
      tail.valid ∧ child.text = tail.render := by
  obtain ⟨_,_,d,rfl⟩ := ok
  cases d with
  | @call _ r _ _ part ts _ _ rule enabled sub checked next =>
    cases next
    have span : sub.forest.flatMap Node.span = part := List.append_cancel_right sub.forest_span
    have text : spelling part = sub.forest.flatMap Node.text := by
      refine (congrArg spelling span.symm).trans ?_
      simp [spelling,List.flatMap_assoc]
      rfl
    have h : Seen e r.rhs sub.forest := ⟨_,_,sub,rfl⟩
    change r ∈ rulesHourSubcomponents at rule
    simp only [rulesHourSubcomponents,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    · obtain ⟨x,tail,eq,hx,t⟩ := h.sep
      obtain ⟨m,rest,rfl,hm,done⟩ := t.next
      refine ⟨_,.minutes e m.text,rfl,by cases e <;> rfl,?_,minute_sound hm,?_⟩
      · simp only [Node.children,eq,done.done,tailFrom]
      change spelling part = _
      simp [text,eq,done.done,hx,Tail.render]
    · obtain ⟨x,tail,eq,hx,t⟩ := h.sep
      obtain ⟨m,rest,rfl,hm,u⟩ := t.next
      obtain ⟨y,more,rfl,hy,v⟩ := u.sep
      obtain ⟨s,fin,rfl,hs,w⟩ := v.next
      rcases w.frac with rfl|⟨f,rfl,hf⟩
      · refine ⟨_,.seconds e m.text s.text [],rfl,by cases e <;> rfl,?_,⟨minute_sound hm,minute_sound hs,.inl rfl⟩,?_⟩
        · simp only [Node.children,eq,tailFrom]
        change spelling part = _
        simp [text,eq,hx,hy,Tail.render]
      · refine ⟨_,.seconds e m.text s.text f.text,rfl,by cases e <;> rfl,?_,⟨minute_sound hm,minute_sound hs,.inr hf⟩,?_⟩
        · simp only [Node.children,eq,tailFrom]
        change spelling part = _
        simp [text,eq,hx,hy,Tail.render]

def Admits (e : Bool) (atoms : List Atom) (xs : List Nat) : Prop :=
  ∀ rest, Nonempty (Derivation {} (productions {}) (context e) atoms (tokens xs ++ rest) rest)

theorem Admits.done : Admits e [] [] := fun _ => ⟨.done⟩

theorem Admits.next (h : Reads nt xs) (next : Admits e atoms ys) :
    Admits e (.call nt [] :: atoms) (xs ++ ys) := by
  obtain ⟨body,rule,ok⟩ := h
  intro ts
  obtain ⟨tail⟩ := next ts
  obtain ⟨child⟩ := ok (tokens ys ++ ts)
  rw [tokens_append,List.append_assoc]
  exact ⟨.call (part := tokens xs) rule (by simp) child rfl tail⟩

theorem Admits.sep (next : Admits e atoms ys) :
    Admits e (separator :: atoms) (Offset.sep e ++ ys) := by
  intro ts
  obtain ⟨tail⟩ := next ts
  rw [tokens_append,List.append_assoc]
  cases e
  · exact ⟨.call (part := []) (by change _ ∈ rulesTimeSeparator;exact .tail _ (.head _))
      (by simp;exact passed false) .done rfl tail⟩
  · exact ⟨.call (part := tokens [58]) (by change _ ∈ rulesTimeSeparator;exact .head _)
      (by simp;exact passed true) (.chars (ps := [point 58]) rfl .done) rfl tail⟩

theorem Admits.frac (h : f = [] ∨ Fraction f) :
    Admits e [.opt (.call .TemporalDecimalFraction [])] f := by
  rcases h with rfl | h
  · exact fun _ => ⟨.skip .done⟩
  intro ts
  have p := (Admits.next (fraction_reads h) (Admits.done (e := e))) ts
  rw [List.append_nil] at p
  obtain ⟨d⟩ := p
  exact ⟨.take d⟩

theorem Admits.sub (rule : Rule.mk [] body .always ∈ productions {} .HourSubcomponents)
    (h : Admits e body xs) : Accepts [.call .HourSubcomponents (param e)] xs := by
  intro ts
  obtain ⟨child⟩ := h ts
  exact ⟨.call (part := tokens xs) rule (by simp) child rfl .done⟩

theorem minutes_reads (e : Bool) (h : Pair 60 m) :
    Accepts [.call .HourSubcomponents (param e)] (Tail.minutes e m).render := by
  have next := Admits.sep (Admits.next (minute_reads h) (Admits.done (e := e)))
  rw [List.append_nil] at next
  exact Admits.sub (by change _ ∈ rulesHourSubcomponents;exact .head _) next

theorem seconds_reads (e : Bool) (h : Pair 60 m) (k : Pair 60 s) (l : f = [] ∨ Fraction f) :
    Accepts [.call .HourSubcomponents (param e)] (Tail.seconds e m s f).render := by
  have next := Admits.sep (Admits.next (minute_reads h) (Admits.sep
    (Admits.next (minute_reads k) (Admits.frac (e := e) l))))
  simp only [Tail.render,List.append_assoc]
  exact Admits.sub (by change _ ∈ rulesHourSubcomponents;exact .tail _ (.head _)) next

end Ecma262.ValueDomain.DateAudit.Offset
