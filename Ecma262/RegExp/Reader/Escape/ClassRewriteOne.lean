module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteRoute

@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

open EscapedRewrite.Classes

def One (k : Context) (n : Nat) (ρ : Env) (nt : NT) (args : List Argument)
    (part : Grammar.Stream) (cs : List Node) (ts us : Grammar.Stream) : Prop :=
  ∃ front ds, Across nt part front ∧ Delta (part ++ ts) (front ++ us) ∧
    DerivesAt k n ρ [.call nt args] (front ++ us) us
      [.production nt front (bindArgs (cfgN k n) ρ args) ds] ∧
    Same nt (.production nt part (bindArgs (cfgN k n) ρ args) cs)
      (.production nt front (bindArgs (cfgN k n) ρ args) ds)

theorem one_leaf (u : k.unicode = true) (mem : r ∈ productions (cfgN k n) nt)
    (sub : Chart.D (cfgN k n) (bindArgs (cfgN k n) ρ args) r.rhs (part ++ ts) ts)
    (d : Chart.D (cfgN k n) ρ [.call nt args] (part ++ ts) ts)
    (ok : recursivelyOrdered d)
    (forest : d.forest = [.production nt part (bindArgs (cfgN k n) ρ args) sub.forest])
    (yes : ready (bindArgs (cfgN k n) ρ args .UnicodeMode) nt = true)
    (no : ¬ structural nt = true)
    (delta : Delta ts us) : One k n ρ nt args part sub.forest ts us := by
  have fixed (clean : NoBreak (spelling part)) : One k n ρ nt args part sub.forest ts us := by
    obtain ⟨e,o,f⟩ := replay_part (c := cfgN k n) k.main d ok
      (by simp [safeAtom,known yes]) delta
    refine ⟨part,_,Across.keep (c := cfgN k n) k.main d clean,delta.left _,
      ⟨e,o,f.trans forest⟩,.fixed _ ?_ _⟩
    intro h;subst nt; exact no rfl
  rcases leaf yes no with tag | rfl
  · rcases isolate (c := cfgN k n) k.main mem tag sub with clean | ⟨p,h,rfl,f⟩
    · exact fixed clean
    obtain ⟨nodes,read,eq⟩ := emit_line (ρ := ρ) (args := args) u tag h
    obtain ⟨a,o,found⟩ := read (.done (ts := us)) trivial
    obtain ⟨b,order,g⟩ := Count.ordered_shift k.main n a o
    rw [f]
    exact ⟨_,nodes,.line tag h,Delta.change [] (.tail _ h) ts us,
      ⟨b,ordered_recursively _ order,g.trans found⟩,eq⟩
  apply fixed
  rw [← List.append_cancel_right d.forest_span]
  exact noBreak_of_good (protected_body (c := cfgN k n) k.main d (s := .escaped) rfl).1

def Reclass (k : Context) (n : Nat) (ρ : Env) (body : List Atom)
    (ts : Grammar.Stream) (xs : List Node) (us : Grammar.Stream) : Prop :=
  ∃ out ys, Tracks body (xs.flatMap Node.span) out ∧ Delta ts (out ++ us) ∧
    DerivesAt k n ρ body (out ++ us) us ys ∧ ClassRow body xs ys

theorem one_branch (act : structural nt = true) (mem : r ∈ productions (cfgN k n) nt)
    (on : ∀ p b, (p,b) ∈ r.conditions → bindArgs (cfgN k n) ρ args p = b)
    (yes : ready (bindArgs (cfgN k n) ρ args .UnicodeMode) nt = true)
    (source : cs.flatMap Node.span = part)
    (sub : Reclass k n (bindArgs (cfgN k n) ρ args) r.rhs (part ++ ts) cs us) :
    One k n ρ nt args part cs ts us := by
  have actual : r ∈ productions {} nt := by
    rw [main_rules (c := cfgN k n) k.main (known yes)] at mem; exact mem
  obtain ⟨_,check,route⟩ := branch act actual yes
  obtain ⟨front,ds,move,delta,⟨d,o,f⟩,row⟩ := sub
  have out := List.append_cancel_right d.forest_span
  rw [f] at out
  rw [source] at move
  refine ⟨front,ds,fun s has => move _ _ (route s has),delta,?_,observe act actual row source out⟩
  have excl : nt ≠ .RegExpUnicodeEscapeSequence := by intro h;subst nt;contradiction
  refine ⟨.call (part := front) (ts := us) mem on d (by rw [check];rfl) .done,?_,?_⟩
  · simp only [recursivelyOrdered,Priority.obeys]
    exact ⟨by simp [orderedChoice,cfgN,config,k.main,excl],o,trivial⟩
  · rw [Derivation.forest,f];rfl

end Ecma262.RegExp.Reader.ClassRewrite
