module

public import Ecma262.Grammar.TokenAudit.FastString.Decimal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {src rest : Source} {p q : CodePoint} {i n : Nat}

/-- Count the remaining points of an escape after its introducer and
first point. In particular, a continuation by CRLF is indivisible. -/
def extraWidth (p : CodePoint) (src : Source) : Option Nat :=
  if simple p then
    if p = 13 ∧ src.head? = some 10 then some 1 else some 0
  else if p = 120 then hexWidth src
  else if p = 117 then unicodeWidth src
  else some (decimalWidth p src)

theorem width (quote : Quote q) (hit : extraWidth p src = some n) : Width c q p src n := by
  unfold extraWidth at hit
  split at hit
  · rename_i ok
    split at hit
    · rename_i yes
      obtain ⟨rfl,head⟩ := yes
      cases hit
      cases src with
      | nil => contradiction
      | cons a tail =>
        cases head
        exact ⟨[10],tail,rfl,rfl,fun _ => crlf quote⟩
    · rename_i no
      cases hit
      exact ⟨[],src,rfl,rfl,fun _ => short quote ok no⟩
  · split at hit
    · subst p; exact hex_width quote hit
    · split at hit
      · subst p; exact unicode_width quote hit
      · rename_i notSimple notHex notUnicode
        cases hit
        have eqx : p = 120 ↔ p.val = 120 := ⟨fun h => h ▸ rfl,fun h => Fin.ext h⟩
        have equ : p = 117 ↔ p.val = 117 := ⟨fun h => h ▸ rfl,fun h => Fin.ext h⟩
        apply decimal_width quote
        rw [eqx] at notHex
        rw [equ] at notUnicode
        simp [simple,notHex,notUnicode] at notSimple
        simp [DecimalDigit];omega

/-- Only an already checked escape can enter a skip state. Recursion
consumes one or two points at a time, independently of input length. -/
def loop (q : CodePoint) : Source → Nat → Nat → Option (Nat × Source)
  | [],_,_ => none
  | _::tail,i,k+1 => loop q tail (i+1) k
  | p::tail,i,0 =>
    if p = q then some (i+1,tail)
    else if p = 10 ∨ p = 13 then none
    else if p ≠ 92 then loop q tail (i+1) 0
    else match tail with
      | [] => none
      | a::more =>
        match extraWidth a more with
        | none => none
        | some k => loop q more (i+2) k

def scan (q : CodePoint) (src : Source) (i : Nat) := loop q src i 0

theorem consume (chunk : Source) : loop q (chunk ++ rest) i chunk.length =
    scan q rest (i + chunk.length) := by
  induction chunk generalizing i with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,List.length_cons,loop.eq_def]
    dsimp only
    rw [ih,show i + 1 + ps.length = i + (ps.length + 1) by omega]

private theorem advance (quote : Quote q) (diff : p ≠ q)
    (one : ∀ t, lexical c (charNT q) (p::src) t ↔ rest = t) (tail : Source) :
    Body c q (p::src) tail ↔ Body c q rest tail := by
  rw [body quote]
  simp [diff,one]

theorem scanned {src : Source} {i : Nat} (quote : Quote q) (hit : scan q src i = some (n,rest)) :
    ∃ chunk : Source, src = chunk ++ rest ∧ n = i + chunk.length ∧
      ∀ t, Body c q src t ↔ t = rest := by
  cases src with
  | nil => contradiction
  | cons p tail =>
    rw [scan,loop.eq_def] at hit
    dsimp only at hit
    split at hit
    · subst p
      cases hit
      have plain : q ≠ 92 := by rcases quote with rfl|rfl <;> decide
      refine ⟨[q],rfl,rfl,fun t => ?_⟩
      rw [body quote]
      simp [bare quote plain,eq_comm]
    rename_i diff
    split at hit <;> try contradiction
    rename_i line
    split at hit
    · rename_i plain
      obtain ⟨chunk,parts,len,valid⟩ := scanned (src := tail) (i := i+1) quote hit
      refine ⟨p::chunk,by rw [parts];rfl,by rw [List.length_cons];omega,fun t => ?_⟩
      rw [←valid t]
      apply advance quote diff
      intro t
      rw [bare quote plain]
      simp [diff,mt Or.inl line,mt Or.inr line]
    rename_i slash
    obtain rfl := Classical.byContradiction slash
    split at hit <;> try contradiction
    rename_i a more
    split at hit <;> try contradiction
    rename_i k size
    obtain ⟨part,later,rfl,rfl,one⟩ := width (c := c) quote size
    rw [consume] at hit
    obtain ⟨chunk,parts,len,valid⟩ := scanned quote hit
    refine ⟨92::a::(part ++ chunk),by rw [parts]; simp,
      by simp only [List.length_cons,List.length_append];omega,fun t => ?_⟩
    exact (advance quote diff one _).trans (valid t)
termination_by src.length
decreasing_by all_goals subst_vars; simp <;> omega

theorem found (quote : Quote q) (hit : scan q src 0 = some (n,rest)) :
    Longest c g (q::src) (q::src.take n) rest := by
  obtain ⟨chunk,eq,len,unique⟩ := scanned (c := c) quote hit
  apply longest quote _ unique
  rw [len,Nat.zero_add,eq,List.take_left]

end Ecma262.Grammar.TokenAudit.FastString
