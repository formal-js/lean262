module

public import Ecma262.RegExp.Reader.Escape.Mixed.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed
open Grammar PatternGrammar Context
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- An ordered grammar fragment for arbitrary following tokens. The
suffix matters in particular for the ordering of surrogate escapes. -/
def Builds (k : Context) (ρ : Env) (rhs : List Atom) (xs : Source) (nodes : List Node) : Prop :=
  ∀ ⦃body tail finish⦄ (next : Chart.D k.cfg ρ body tail finish), ordered next →
    ∃ d : Chart.D k.cfg ρ (rhs ++ body) (input xs ++ tail) finish,
      ordered d ∧ d.forest = nodes ++ next.forest

abbrev prod (k : Context) (ρ : Env) (nt : NT) (a : List Argument) (xs : Source) (nodes : List Node) :=
  Node.production nt (input xs) (bindArgs k.cfg ρ a) nodes

abbrev Single (k : Context) (ρ : Env) (nt : NT) (a : List Argument) (xs : Source) (nodes : List Node) :=
  Builds k ρ [.call nt a] xs [prod k ρ nt a xs nodes]

variable {k : Context} {ρ : Env} {nt : NT} {a : List Argument} {xs ys : Source} {ns ms : List Node}
  {bs cs : List Atom}

theorem Builds.plus (left : Builds k ρ bs xs ns) (right : Builds k ρ cs ys ms) :
    Builds k ρ (bs ++ cs) (xs ++ ys) (ns ++ ms) := by
  intro tail ts finish d ok
  obtain ⟨y,h,e⟩ := right d ok
  obtain ⟨x,f,g⟩ := left y h
  rw [show input (xs ++ ys) = input xs ++ input ys from List.map_append,
    List.append_assoc,List.append_assoc,List.append_assoc]
  exact ⟨x,f,by rw [g,e]⟩

theorem empty : Builds k ρ [] [] [] := by intro _ _ _ d ok; exact ⟨d,ok,rfl⟩

theorem termChars (ps : Source) :
    Builds k ρ [.chars (ps.map Fin.val)] ps [.terminal (input ps)] := by
  intro body tail finish d good
  exact ⟨Derivation.chars (ps := ps) (ts := tail) rfl d,good,rfl⟩

theorem rule (r : Rule) (mem : r ∈ productions k.cfg nt)
    (on : ∀ p b, (p,b) ∈ r.conditions → bindArgs k.cfg ρ a p = b)
    (check : r.check.holds k.cfg (spelling (input xs)) = true)
    (priority : ∀ tail, firstMatch k.cfg (productions k.cfg) (bindArgs k.cfg ρ a) nt
      (input xs ++ tail) r)
    (sub : Builds k (bindArgs k.cfg ρ a) r.rhs xs ns) : Single k ρ nt a xs ns := by
  intro body tail finish d ok
  obtain ⟨inside,yes,tree⟩ := sub (Derivation.done (ts := tail)) True.intro
  simp only [Derivation.forest,List.append_nil] at tree
  have adjusted : ∃ inner : Chart.D k.cfg (bindArgs k.cfg ρ a) r.rhs (input xs ++ tail) tail,
      ordered inner ∧ inner.forest = ns := by
    rw [← List.append_nil r.rhs]
    exact ⟨inside,yes,tree⟩
  obtain ⟨inner,valid,shown⟩ := adjusted
  refine ⟨.call (part := input xs) (ts := tail) mem on inner check d,?_,?_⟩
  · simp only [ordered]; exact ⟨priority _,valid,ok⟩
  · simp only [Derivation.forest,shown]; rfl

theorem wrap (rhs : List Atom) (mem : ⟨[],rhs,.always⟩ ∈ productions k.cfg nt)
    (free : nt ≠ .RegExpUnicodeEscapeSequence := by decide)
    (sub : Builds k (bindArgs k.cfg ρ a) rhs xs ns) :
    Single k ρ nt a xs ns :=
  rule ⟨[],rhs,.always⟩ mem (by simp) rfl (fun _ => k.unranked free) sub

theorem sourceChar (k : Context) (ρ : Env) (p : CodePoint) :
    Single k ρ .SourceCharacter [] [p] [.terminal (input [p])] := by
  apply wrap [.char .any] (.head _) (by decide)
  intro body tail finish d good
  exact ⟨.char (p := p) rfl d,good,rfl⟩

abbrev baseEnv := fun _ : Param => false
abbrev basic (nt : NT) (xs : Source) (children : List Node) := Node.production nt (input xs) baseEnv children
abbrev hdigit (p : CodePoint) := basic .HexDigit [p] [.terminal (input [p])]

def quad (v : CodePoint) : Source := [50,48,50,v]
def hexes (v : CodePoint) : List Node := [hdigit 50,hdigit 48,hdigit 50,hdigit v]
abbrev quadNode (v : CodePoint) := basic .Hex4Digits (quad v) (hexes v)

private theorem hex (k : Context) (p : CodePoint) (mem : p ∈ [48,50,56,57]) :
    Builds k baseEnv [.call .HexDigit []] [p] [hdigit p] := by
  change Single k baseEnv .HexDigit [] [p] _
  refine wrap [.chars [p.val]] ?_ (by decide) (termChars [p])
  change _ ∈ rulesHexDigit
  simp at mem
  rcases mem with rfl|rfl|rfl|rfl <;> decide

theorem readQuad (k : Context) (ρ : Env) {p : CodePoint} (h : p = 56 ∨ p = 57) :
    Builds k ρ [.call .Hex4Digits []] (quad p) [quadNode p] := by
  change Single k ρ .Hex4Digits [] (quad p) _
  apply wrap _ (.head _) (by decide)
  exact Builds.plus (hex k 50 (by decide)) (Builds.plus (hex k 48 (by decide))
    (Builds.plus (hex k 50 (by decide)) (hex k p (by rcases h with rfl|rfl <;> decide))))

def quadChildren (k : Context) (p : CodePoint) : List Node :=
  [.terminal (input [117]), if k.unicode then basic .HexNonSurrogate (quad p) [quadNode p]
    else quadNode p]

theorem readEscape (k : Context) {p : CodePoint} (last : p = 56 ∨ p = 57) :
    Single k k.charEnv .RegExpUnicodeEscapeSequence single (117 :: quad p) (quadChildren k p) := by
  rw [quadChildren]
  split
  · rename_i unicode
    have middle : Single k k.unicodeEnv .HexNonSurrogate [] (quad p) [quadNode p] := by
      apply rule ⟨[],_,.nonSurrogate⟩ (.head _) (by simp) _ (fun _ => k.unranked (by decide))
      · exact readQuad k baseEnv last
      · rcases last with rfl|rfl <;> rfl
    refine rule rulesRegExpUnicodeEscapeSequence[3] (by exact List.getElem_mem ..)
      ?_ rfl (fun tail => k.unicode_order last tail) (Builds.plus (termChars [117]) middle)
    simp only [rulesRegExpUnicodeEscapeSequence,List.getElem_cons_succ,List.getElem_cons_zero,
      List.mem_singleton]
    rintro _ _ ⟨⟩
    exact k.mode.trans unicode
  · rename_i bmp
    have off := Bool.eq_false_iff.mpr bmp
    refine rule rulesRegExpUnicodeEscapeSequence[4] (by exact List.getElem_mem ..)
      ?_ rfl (fun _ => k.bmp_order off _) (Builds.plus (termChars [117]) (readQuad k k.unicodeEnv last))
    simp only [rulesRegExpUnicodeEscapeSequence,List.getElem_cons_succ,List.getElem_cons_zero,
      List.mem_singleton]
    rintro _ _ ⟨⟩
    exact k.mode.trans off

end Ecma262.RegExp.Reader.Respell.Mixed
