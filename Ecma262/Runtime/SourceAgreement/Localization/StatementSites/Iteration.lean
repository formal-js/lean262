module

public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites.Declarations
public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Dispatch
public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Header

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites
open Grammar Layouts Nesting
namespace Iteration

def clear (l : Int) (slots : List Atom) :=
  check l 0 slots && slots.all (fun a => match a with | .token .. => false | _ => true)

def marked (slots : List Atom) (n : Nat) :=
  clear 0 (slots.take n) && (slots.drop n).head? == some (.word [59])

def valid (classic : Bool) (slots : List Atom) :=
  if classic then (List.range slots.length).any (marked slots)
  else clear 1 slots

def bodyTest (c : Config) (classic : Bool) (r : List Atom) :=
  Enclosure.isolated c 0 r && clear 0 r &&
    match r with
    | .word [40] :: tail => match tail.reverse with
      | .word [41] :: inner => valid classic inner.reverse
      | _ => false
    | _ => false

def test (c : Config) (classic : Bool) (r : List Atom) :=
  match r.reverse with
  | last :: more => last == ForSites.stmt && match more.reverse with
    | .word [102,111,114] :: .word [97,119,97,105,116] :: _ => !classic
    | .word [102,111,114] :: front => bodyTest c classic front
    | _ => false
  | _ => false

set_option maxRecDepth 8192 in
theorem certified (c : Config) (goal : nt ∈ [NT.ForStatement,.ForInOfStatement]) :
    (rows c nt).all (test c (nt == .ForStatement)) := by
  simp at goal
  rcases goal with rfl|rfl
  · rfl
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

theorem summaryOf (f : Fits c env slots xs) (ok : clear l slots) :
    Summary l 0 (xs.flatMap Node.span) :=
  Semi.through f (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2

/-- A classic for header necessarily has a visible semicolon at the
first level inside its parentheses. The semicolon in a lexical
declaration can be hidden in a child, but the second is always direct. -/
theorem saw (f : Fits c env slots xs) (ok : valid classic slots) :
    (¬Summary 1 0 (xs.flatMap Node.span)) ↔ classic = true := by
  cases classic with
  | false => simp [summaryOf f (l := 1) ok]
  | true =>
    simp only [valid,ite_true,List.any_eq_true] at ok
    obtain ⟨n,_,hit⟩ := ok
    obtain ⟨start,semi⟩ := Bool.and_eq_true_iff.mp hit
    rw [←List.take_append_drop n slots] at f
    obtain ⟨ys,zs,rfl,p,q⟩ := Headers.separate f
    have element := beq_iff_eq.mp semi
    cases eq : slots.drop n with
    | nil => rw [eq] at element; contradiction
    | cons a more =>
      rw [eq] at element q
      cases element
      obtain ⟨t,tail,rfl,w,_⟩ := Holes.stripWord q
      refine ⟨fun _ => rfl,fun _ low => ?_⟩
      have bound := low.lower (ys.flatMap Node.span) t (tail.flatMap Node.span)
        (by simp [Node.span])
      rw [(summaryOf p (l := 0) start).balance,stamp,w] at bound
      contradiction

def Head (classic : Bool) (ts : Stream) :=
  (classic = false ∧ ∃ t tail, ts = t :: tail ∧ t.text.map Fin.val = ForSites.awaitWord) ∨
    ∃ op inside last tail, ts = (op :: (inside ++ [last])) ++ tail ∧
      op.text.map Fin.val = [40] ∧ Enclosure.Whole (op :: (inside ++ [last])) ∧
      depth (op :: (inside ++ [last])) = 0 ∧ ((¬Summary 1 0 inside) ↔ classic = true)

theorem body (f : Fits c env slots xs) (ok : bodyTest c classic slots) (suffix : Stream) :
    Head classic (xs.flatMap Node.span ++ suffix) := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨iso,pass⟩ := Bool.and_eq_true_iff.mp first
  have whole := Enclosure.whole f iso
  have zero := (summaryOf f pass).balance
  split at last
  · rename_i tail
    split at last
    · rename_i inner eq
      have same := congrArg List.reverse eq
      rw [List.reverse_reverse,List.reverse_cons] at same
      obtain ⟨op,ys,rfl,w,more⟩ := Holes.stripWord f
      rw [same] at more
      obtain ⟨zs,r,rfl,_,q⟩ := Holes.stripLast more
      simp only [List.flatMap_cons,Node.span,List.singleton_append,List.flatMap_append,
        List.flatMap_nil,List.append_nil] at whole zero ⊢
      exact .inr ⟨op,_,r,suffix,rfl,w,whole,zero,saw q last⟩
    · contradiction
  · contradiction

theorem parts (p : Licensed c nt env ts rest xs)
    (mem : nt ∈ [NT.ForStatement,.ForInOfStatement]) :
    ∃ t tail, ts = t :: tail ∧ t.text.map Fin.val = [102,111,114] ∧ Head (nt == .ForStatement) tail := by
  have syn : LexicalAudit.syntactic nt := by simp at mem;rcases mem with rfl|rfl <;> rfl
  obtain ⟨r,m,f⟩ := layout syn p
  have checked := List.all_eq_true.mp (certified c mem) _ m
  unfold test at checked
  split at checked
  · rename_i final pre eq
    obtain ⟨a,yes⟩ := Bool.and_eq_true_iff.mp checked
    rw [beq_iff_eq.mp a] at eq
    obtain ⟨ys,tail,_,same,front,_⟩ := ForSites.ending f (p.children syn) eq
    rw [←p.span,same,List.flatMap_append,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
    split at yes
    · rename_i tail eq
      rw [eq] at front
      obtain ⟨t,_,rfl,w,more⟩ := Holes.stripWord front
      obtain ⟨u,_,rfl,z,_⟩ := Holes.stripWord more
      exact ⟨t,_,rfl,w,.inl ⟨(Bool.not_eq_true' _).mp yes,u,_,rfl,z⟩⟩
    · rename_i tail _ eq
      rw [eq] at front
      obtain ⟨t,_,rfl,w,more⟩ := Holes.stripWord front
      exact ⟨t,_,rfl,w,body more yes _⟩
    · contradiction
  · contradiction

theorem disjoint (p : Head true ts) (q : Head false ts) : False := by
  obtain ⟨op,inside,last,tail,rfl,w,x,u,e⟩ := p.resolve_left (by simp)
  rcases q with ⟨_,t,_,h,a⟩|⟨first,mid,r,rest,h,_,y,v,k⟩
  · cases h; rw [w] at a; contradiction
  · have same := x.unique y u v h
    cases Holes.sameInside same
    exact Bool.noConfusion (k.mp (e.mpr rfl))

def names := [NT.DoWhileStatement,.WhileStatement,.ForStatement,.ForInOfStatement]

inductive Shape : NT → Stream → Prop
  | after (t : Token) (w : t.text.map Fin.val = [100,111]) : Shape .DoWhileStatement (t :: tail)
  | before (t : Token) (w : t.text.map Fin.val = [119,104,105,108,101]) :
      Shape .WhileStatement (t :: tail)
  | classic (t : Token) (w : t.text.map Fin.val = [102,111,114]) (h : Head true tail) :
      Shape .ForStatement (t :: tail)
  | iter (t : Token) (w : t.text.map Fin.val = [102,111,114]) (h : Head false tail) :
      Shape .ForInOfStatement (t :: tail)

theorem Shape.unique (p : Shape x ts) (q : Shape y ts) : x = y := by
  cases p <;> cases q <;> first
    | rfl
    | exact (disjoint (by assumption) (by assumption)).elim
    | grind

theorem shape (p : Licensed c nt env ts rest xs) (mem : nt ∈ names) :
    Shape nt ts := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · obtain ⟨_,mem,f⟩ := layout rfl p
    change _ ∈ [([Atom.word [100,111],.call .Statement yAr,.word [119,104,105,108,101],
      .word [40],expr,.word [41],.word [59]])] at mem
    cases List.mem_singleton.mp mem
    obtain ⟨t,_,rfl,w,_⟩ := Holes.stripWord f
    rw [←p.span]
    exact .after _ w
  · obtain ⟨_,mem,f⟩ := layout rfl p
    change _ ∈ [([Atom.word [119,104,105,108,101],.word [40],expr,.word [41],
      .call .Statement yAr])] at mem
    cases List.mem_singleton.mp mem
    obtain ⟨t,_,rfl,w,_⟩ := Holes.stripWord f
    rw [←p.span]
    exact .before _ w
  · obtain ⟨t,_,rfl,w,h⟩ := parts p (.head _)
    exact .classic _ w h
  · obtain ⟨t,_,rfl,w,h⟩ := parts p (.tail _ (.head _))
    exact .iter _ w h

end Iteration

theorem iteration : Stable .IterationStatement := by
  intro _ _ _ _ _ _ p q
  obtain ⟨_,m,_,rfl,h⟩ := Dispatch.child (names := Iteration.names) (args := fun _ => yAr) p rfl rfl
  obtain ⟨_,k,_,rfl,g⟩ := Dispatch.child (names := Iteration.names) (args := fun _ => yAr) q rfl rfl
  cases (Iteration.shape h m).unique (Iteration.shape g k)
  exact ⟨rfl,rfl⟩

theorem unarySafe {names : List NT} {args : NT → List Argument}
    (layout : rows c nt = names.map (fun k => [Atom.call k (args k)])) (ok : Stable nt) :
    Residual.Safe c n m d nt := by
  rintro _ ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩
  obtain ⟨tags,widths⟩ := ok p q
  rcases bad with ⟨diff,_⟩|⟨_,_,diff⟩
  · rw [layout] at l r
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
    rw [a.tags,b.tags] at tags
    have equal := (Tag.call.inj (List.cons.inj tags).1).1
    cases equal
    exact diff rfl
  · exact diff widths

theorem iterationSafe (c : Config) (n m d : Nat) :
    Residual.Safe c n m d .IterationStatement :=
  unarySafe (names := Iteration.names) (args := fun _ => yAr) rfl iteration

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites
