module

public import Ecma262.RegExp.Property.Categories
public import Ecma262.Grammar.LexicalAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.FormatControls
open RegExp.Property.Data

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Use the pinned General_Category property and its UCD short alias. -/
def format (n : Nat) : Bool :=
  ((categoryAlias (RegExp.Property.Data.spelling "Cf") >>= category).map (· n)).getD false

def IsFormat (p : CodePoint) := format p.val = true

/-- This interval certificate is checked below against the generated
Unicode property, rather than assuming agreement between two tables. -/
private def ranges : List (Nat × Nat) :=
  [(173,173), (1536,1541), (1564,1564), (1757,1757), (1807,1807), (2192,2193),
   (2274,2274), (6158,6158), (8203,8207), (8234,8238), (8288,8292), (8294,8303),
   (65279,65279), (65529,65531), (69821,69821), (69837,69837), (78896,78911), (113824,113827),
   (119155,119162), (917505,917505), (917536,917631)]

private theorem agrees (n : Nat) :
    format n = ranges.any (fun (a,b) => decide (a ≤ n ∧ n ≤ b)) := rfl

def points := ranges.flatMap fun (a,b) => List.range' a (b+1-a)

theorem mem_points (n : Nat) : n ∈ points ↔ format n = true := by
  rw [points,List.mem_flatMap,agrees,List.any_eq_true]
  apply exists_congr
  rintro ⟨a,b⟩
  simp only [List.mem_range',Nat.one_mul,decide_eq_true_eq]
  constructor
  · rintro ⟨mem,i,lt,rfl⟩
    exact ⟨mem,by omega⟩
  · rintro ⟨mem,lo,hi⟩
    exact ⟨mem,n-a,by omega,by omega⟩

/-- In particular the only format controls admitted by ID_Continue
are the two join controls. None has ID_Start. -/
private def tests (n : Nat) :=
  127 < n && n != 8232 && n != 8233 &&
  !([32,160,5760,8239,8287,12288].contains n || decide (8192 ≤ n ∧ n ≤ 8202)) &&
  !ID_Start n && (ID_Continue n == (n == 8204 || n == 8205))

private theorem checked : points.all tests = true := by decide +kernel

theorem facts {p : CodePoint} (cf : IsFormat p) :
    127 < p.val ∧ p.val ≠ 8232 ∧ p.val ≠ 8233 ∧
    Class.space.accepts p = false ∧ ID_Start p.val = false ∧
    (ID_Continue p.val = true ↔ p.val = 8204 ∨ p.val = 8205) := by
  have h := List.all_eq_true.mp checked p.val ((mem_points _).mpr cf)
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true',
    beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,by rw [h.2]; simp⟩

theorem identifier {p : CodePoint} (cf : IsFormat p) :
    identifierCharAllowed true p = false ∧
    (identifierCharAllowed false p = true ↔ p.val = 8204 ∨ p.val = 8205) := by
  obtain ⟨high,_,_,_,start,part⟩ := facts cf
  simp [identifierCharAllowed,start,part,show p.val ≠ 36 by omega,show p.val ≠ 95 by omega]

theorem identifier_grammar {p : CodePoint} (cf : IsFormat p) (c : Config) (tail rest : Source) :
    ¬lexical c .IdentifierStartChar (p :: tail) rest ∧
    (lexical c .IdentifierPartChar (p :: tail) rest ↔
      (p.val = 8204 ∨ p.val = 8205) ∧ rest = tail) := by
  obtain ⟨start,part⟩ := identifier cf
  exact ⟨fun h => by
    have := (LexicalAudit.char_iff c true p tail rest).mp h
    rw [start] at this
    exact Bool.noConfusion this.1,
    (LexicalAudit.char_iff c false p tail rest).trans (and_congr_left' part)⟩

end Ecma262.Grammar.FormatControls
