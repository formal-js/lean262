module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteDomain

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell.Mixed Respell.Mixed.Context
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

namespace Bar

/-- A separator following an as yet unconsumed flat prefix. -/
def Pending (ys : Source) (ts : Grammar.Stream) := ∃ xs, Flat xs ∧ ts = input (xs ++ 124 :: ys)

def tracked : NT → Bool
  | .Alternative | .Term | .Atom | .Assertion | .Quantifier | .QuantifierPrefix
  | .CharacterClass | .PatternCharacter => true
  | _ => false

/-- A forbidden initial terminal blocks the entire rule, regardless of
what the rest might parse. Otherwise recurse through the next call or
single non-bar terminal. -/
def respects : List Atom → Bool
  | [] => true
  | .call nt _ :: more => tracked nt && respects more
  | .chars (n :: ns) :: more =>
    n != 124 && ([92,42,43,63,40,41,91,93,123,125,124].contains n || (ns.isEmpty && respects more))
  | _ => false

theorem table (nt : NT) :
    (!tracked nt || nt == .PatternCharacter || (productions {} nt).all (fun r => respects r.rhs)) = true := by
  cases nt <;> rfl

variable {ts rest : Grammar.Stream} {ys : Source} {p : CodePoint} {ps : Source}
    {ρ : Env} {c : Config} {body : List Atom}

theorem head (h : Pending ys (input (p :: ps) ++ ts)) (neq : p.val ≠ 124) :
    Simple p.val ∧ Pending ys (input ps ++ ts) := by
  obtain ⟨xs,flat,split⟩ := h
  cases xs with
  | nil =>
    have hp : p = 124 := by simpa [input] using congrArg (fun t : Token => t.text) (List.cons.inj split).1
    subst p;contradiction
  | cons x xs =>
    have hp : p = x := by simpa [input] using congrArg (fun t : Token => t.text) (List.cons.inj split).1
    subst x
    exact ⟨flat _ (.head _),xs,fun q m => flat q (.tail _ m),(List.cons.inj split).2⟩

theorem character {r : Rule} {part : Grammar.Stream} (mem : r ∈ productions c .PatternCharacter)
    (sub : Chart.D c ρ r.rhs (part ++ ts) ts) (valid : r.check.holds c (spelling part))
    (h : Pending ys (part ++ ts)) : Pending ys ts := by
  change r ∈ rulesPatternCharacter at mem
  cases List.mem_singleton.mp mem
  obtain ⟨r,s,rule,_,_,⟨d⟩,_⟩ := Notation.alternative_iff.mp
    (show Derives c ρ [.call .SourceCharacter []] (part ++ ts) ts from ⟨sub⟩)
  change r ∈ rulesSourceCharacter at rule
  cases List.mem_singleton.mp rule
  obtain ⟨p,eq⟩ := Inverse.source d
  have span := List.append_cancel_right d.forest_span
  rw [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at span
  subst part
  change (!SyntaxCharacter.contains [p.val]) = true at valid
  simp [SyntaxCharacter] at valid
  exact (head (p := p) (ps := []) h (by grind)).2

private theorem known {nt : NT} (yes : tracked nt) : UnicodeDisplay.role nt ≠ .unknown := by
  cases nt <;> first | contradiction | decide

theorem preserve (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (safe : respects body) (pending : Pending ys ts) :
    Pending ys rest := by
  induction d with
  | done => exact pending
  | @chars text _ _ _ _ ps eq _ ih =>
    subst text
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp only [List.map_cons,respects,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at safe
      obtain ⟨simple,next⟩ := head pending safe.1
      rcases safe.2 with m|⟨empty,ok⟩
      · exact (simple (List.contains_iff_mem.mp m)).elim
      have eq : ps = [] := by simpa using empty
      subst ps;exact ih ok next
  | @call nt r _ _ _ _ _ _ mem _ sub check _ left right =>
    obtain ⟨track,ok⟩ := Bool.and_eq_true_iff.mp safe
    apply right ok
    by_cases raw : nt = .PatternCharacter
    · subst nt; exact character mem sub check pending
    rw [UnicodeDisplay.main_rules main (known track)] at mem
    have rules := table nt
    simp [track,raw] at rules
    exact left (rules _ mem) pending
  | _ => contradiction


private theorem last {ys : Source} (p : Pending ys (input [124] ++ ts)) :
    ts = input ys := by
  obtain ⟨zs,flat,e⟩ := p
  cases zs with
  | nil => exact (List.cons.inj e).2
  | cons q qs =>
    have h : (124 : CodePoint) = q := by
      simpa [input] using congrArg (fun t : Token => t.text) (List.cons.inj e).1
    subst q
    exact False.elim ((flat 124 (.head _)) (by decide))

variable {xs : Source}

private theorem parts (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ row ts []) (flat : Flat xs) (eq : ts = input (xs ++ 124 :: ys)) :
    ∃ x z y, d.forest = [x,z,y] ∧ x.span = input xs ∧ y.span = input ys := by
  cases d with
  | @call _ r _ _ part tail _ _ mem on sub valid rest =>
    have p := preserve main
      (show Chart.D c ρ [.call .Alternative pass] (part ++ tail) tail from
        .call mem on sub valid .done) rfl (ys := ys) ⟨xs,flat,eq⟩
    cases rest with
    | @chars _ _ _ end' _ ps match' right =>
      have width : ps = [124] := by
        rcases ps with _|⟨q,_|⟨w,ws⟩⟩ <;> simp at match'
        exact congrArg (fun p => [p]) (Fin.ext match')
      subst ps
      have endeq := last p
      have start : part = input xs := by
        rw [endeq,show input (xs ++ 124 :: ys) = input xs ++ input (124 :: ys) from List.map_append] at eq
        exact List.append_cancel_right (show part ++ input (124 :: ys) = input xs ++ input (124 :: ys) from eq)
      obtain ⟨u,f,cs,tree⟩ := Inverse.one right
      have span := right.forest_span
      rw [tree,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_nil,Node.span] at span
      rw [Derivation.forest,Derivation.forest,tree]
      exact ⟨_,_,_,rfl,start,span.trans endeq⟩

private theorem disj (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ [.call .Disjunction pass] ts []) (flat : Flat xs)
    (eq : ts = input (xs ++ 124 :: ys)) :
    ∃ us e x z y, d.forest = [.production .Disjunction us e [x,z,y]] ∧
      x.span = input xs ∧ y.span = input ys := by
  cases d with
  | @call _ _ _ _ part _ _ _ mem _ sub _ next =>
    cases next
    change _ ∈ rulesDisjunction at mem
    rcases List.mem_cons.mp mem with rfl|last
    · obtain ⟨zs,_,never⟩ := preserve main sub rfl (ys := ys) ⟨_,flat,eq⟩
      simp [input] at never
    cases List.mem_singleton.mp last
    obtain ⟨x,z,y,f,a,b⟩ := parts main sub flat eq
    exact ⟨part,bindArgs c ρ pass,x,z,y,
      congrArg (fun cs => [Node.production .Disjunction part (bindArgs c ρ pass) cs]) f,a,b⟩

theorem fork (main : (c.annexB && !c.unicodePattern) = false)
    {args : List Argument} (d : Parse c .Pattern args ts) (flat : Flat xs)
    (eq : ts = input (xs ++ 124 :: ys)) : Fork (root d) xs ys := by
  cases d with
  | @call _ _ _ _ part _ _ _ mem _ sub _ next =>
    cases next
    change _ ∈ rulesPattern at mem
    cases List.mem_singleton.mp mem
    obtain ⟨us,e,x,z,y,h,a,b⟩ := disj main sub flat eq
    refine ⟨part,us,bindArgs c (fun _ => false) args,e,x,z,y,?_,a,b⟩
    apply List.singleton_inj.mp
    rw [← root_forest]
    exact congrArg (fun cs => [Node.production .Pattern part (bindArgs c (fun _ => false) args) cs]) h

end Bar

end Ecma262.RegExp.Reader.UnicodeRewrite
