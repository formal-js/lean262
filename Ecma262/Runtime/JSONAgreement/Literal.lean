module

public import Ecma262.Runtime.JSONAgreement.Route
public import Ecma262.Runtime.SourceAgreement.Localization.Syntax

@[expose] public section

namespace Ecma262.Runtime.JSONAgreement.Prefix
open Grammar JSONScript.Lexical SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {nt : NT} {env : Env} {t : Token} {start rest ts : Stream} {xs : List Node}

def category : List Nat → NT
  | 110 :: _ => .NullLiteral
  | 116 :: _ | 102 :: _ => .BooleanLiteral
  | 34 :: _ => .StringLiteral
  | _ => .NumericLiteral

def literals : List NT := [.NullLiteral,.BooleanLiteral,.StringLiteral,.NumericLiteral]

theorem recognized {ps : Source} (kind : literals.contains nt) (first : Starter ps)
    (sub : Derivation {} (productions {}) env [.call nt []] (input ps) []) :
    atom (ps.map Fin.val) ∧ category (ps.map Fin.val) = nt := by
  simp only [literals,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  · have parse : Nonempty (Parse {} .NullLiteral [] (input ps)) := by
      generalize h : input ps = source at sub ⊢
      cases sub with
      | call row enabled d check next =>
        cases next
        exact ⟨.call row enabled d check .done⟩
    obtain ⟨r,mem,h⟩ := inspect (nt := .NullLiteral) (xs := ps) (ys := []) parse
    change r ∈ rulesNullLiteral at mem
    cases List.mem_singleton.mp mem
    rw [fixed_word h]
    exact ⟨rfl,rfl⟩
  · have parse : Nonempty (Parse {} .BooleanLiteral [] (input ps)) := by
      generalize h : input ps = source at sub ⊢
      cases sub with
      | call row enabled d check next =>
        cases next
        exact ⟨.call row enabled d check .done⟩
    obtain ⟨r,mem,h⟩ := inspect (nt := .BooleanLiteral) (xs := ps) (ys := []) parse
    change r ∈ rulesBooleanLiteral at mem
    simp only [rulesBooleanLiteral,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rw [fixed_word h] <;> exact ⟨rfl,rfl⟩
  · obtain ⟨p,ps,rfl,hp⟩ := first
    have yes : possible .StringLiteral p.val := first_of_derive p hp sub (input ps) rfl
    have table : starts.all (fun n => !possible .StringLiteral n || n == 34) := by decide +kernel
    have q : p.val = 34 := beq_iff_eq.mp
      ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp table _ hp)).resolve_left (by simp [yes]))
    rw [List.map_cons,q]
    exact ⟨rfl,rfl⟩
  · obtain ⟨p,ps,rfl,hp⟩ := first
    have yes : possible .NumericLiteral p.val := first_of_derive p hp sub (input ps) rfl
    have table : starts.all (fun n => !possible .NumericLiteral n || JSONScript.Lexical.digits.contains n) :=
      by decide +kernel
    have q : p.val ∈ JSONScript.Lexical.digits := List.contains_iff_mem.mp
      ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp table _ hp)).resolve_left (by simp [yes]))
    simp only [JSONScript.Lexical.digits,List.mem_cons,List.not_mem_nil,or_false] at q
    rw [List.map_cons]
    rcases q with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> exact ⟨rfl,rfl⟩

theorem no_identifier {ps : Source} (first : Starter ps) (k : Kind)
    (valid : begins k (ps.map Fin.val))
    (sub : Derivation {} (productions {}) env [.call .IdentifierName []] (input ps) [])
    (checked : (!ReservedWord.contains (ps.map Fin.val)) = true) : False := by
  obtain ⟨p,ps,rfl,hp⟩ := first
  have yes : possible .IdentifierName p.val := first_of_derive p hp sub (input ps) rfl
  have table : starts.all (fun n => !possible .IdentifierName n || letters.contains n) := by decide +kernel
  have q : p.val ∈ letters := List.contains_iff_mem.mp
    ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp table _ hp)).resolve_left (by simp [yes]))
  simp only [letters,List.mem_cons,List.not_mem_nil,or_false] at q
  cases k <;> rcases q with h|h|h <;> rw [List.map_cons,h] at valid checked <;> try contradiction
  all_goals
    simp [begins,atom,keywords,JSONScript.Lexical.digits] at valid
    rw [valid] at checked
    contradiction

theorem identifier (start : Starter t.text) (k : Kind) (valid : begins k (t.text.map Fin.val))
    (ok : Licensed {} .Identifier env ts rest xs) (eq : ts ++ rest = t :: tail) : False := by
  obtain ⟨r,mem,_,check,sub,_⟩ := ok
  change r ∈ rulesIdentifier at mem
  cases List.mem_singleton.mp mem
  generalize h : ts ++ rest = actual at sub
  rw [eq] at h
  cases h
  cases sub with
  | token lexical next =>
    cases next
    have same := List.append_cancel_right (show ts ++ rest = [t] ++ rest from eq)
    subst ts
    simp only [spelling,List.flatMap_cons,List.flatMap_nil,List.append_nil] at check
    exact no_identifier start k valid lexical check

theorem literal (first : Starter t.text) (ok : Licensed {} .Literal env ts rest xs)
    (eq : ts ++ rest = t :: tail) :
    atom (t.text.map Fin.val) ∧ rest = tail ∧
    ∃ d : Derivation {} (productions {}) env [.call (category (t.text.map Fin.val)) []]
        (input t.text) [], xs = [.token (category (t.text.map Fin.val)) t d.forest] ∧
      literals.contains (category (t.text.map Fin.val)) := by
  obtain ⟨r,mem,_,_,sub,rfl⟩ := ok
  have alt : ∃ n, literals.contains n ∧ r.rhs = [.token n []] := by
    change r ∈ rulesLiteral at mem
    simp only [rulesLiteral,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨.NullLiteral,rfl,rfl⟩
    · exact ⟨.BooleanLiteral,rfl,rfl⟩
    · exact ⟨.NumericLiteral,rfl,rfl⟩
    · exact ⟨.StringLiteral,rfl,rfl⟩
  obtain ⟨n,kind,form⟩ := alt
  generalize h : r.rhs = body at sub
  rw [form] at h
  cases h
  generalize h : ts ++ rest = actual at sub
  rw [eq] at h
  cases h
  cases sub with
  | token lexical next =>
    cases next
    obtain ⟨valid,id⟩ := recognized kind first lexical
    subst n
    exact ⟨valid,rfl,lexical,rfl,kind⟩

theorem literal_unique (first : Starter t.text) : Determined .Literal clear [t] rest := by
  intro xs ys x y p q left right
  obtain ⟨_,_,a,rfl,kind⟩ := literal first p rfl
  obtain ⟨_,_,b,rfl,_⟩ := literal first q rfl
  have cat : TokenCategory (category (t.text.map Fin.val)) := by
    generalize category (t.text.map Fin.val) = tag at kind ⊢
    simp only [literals,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> unfold TokenCategory <;> decide +kernel
  have single {n : NT} (p : Parse {} n [] (input t.text)) : p.forest = [root p] := by
    generalize input t.text = toks at p
    cases p with
    | call _ _ _ _ next => cases next; simp [root,Derivation.forest]
  have same : a.forest = b.forest := (single a).trans
    ((congrArg (fun x => [x]) (tokenUnique {} cat _ a b)).trans (single b).symm)
  rw [←same] at right
  obtain ⟨_,rfl,h,_⟩ := one left
  obtain ⟨_,rfl,k,_⟩ := one right
  change Refines {} (.token _ _ _) _ at h k
  cases h; cases k
  rfl

end Ecma262.Runtime.JSONAgreement.Prefix
