module

public import Ecma262.Grammar.Tree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.JSONScript
namespace Keyword

def separators : List Nat := [9,10,13,32,44,93,125,41,58,91,123,34]

def plain (n : Nat) : Bool :=
  n == 36 || n == 95 || ID_Start n || ID_Continue n

set_option maxHeartbeats 4000000 in
private theorem excluded : separators.all (fun n => n != 92 && !plain n) = true := by
  decide +kernel

/-- A separator before any escape bounds the span. A backslash cancels
the bound because an escape itself can contain braces. -/
def protectedLength : List Nat → Nat
  | [] => 0
  | d :: ds => if d = 92 then 0 else if plain d then protectedLength ds else ds.length+1

private theorem bounded (ds : List Nat) : protectedLength ds ≤ ds.length := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih => rw [protectedLength,List.length_cons]; split <;> first | omega | split <;> omega

def names : List NT := [.IdentifierName,.IdentifierStart,.IdentifierPart,
  .IdentifierStartChar,.IdentifierPartChar,.UnicodeIDStart,.UnicodeIDContinue]

def subset : List Atom → Bool
  | [] => true
  | .call nt [] :: more => names.contains nt && subset more
  | .char .idStart :: more | .char .idContinue :: more => subset more
  | .chars [92] :: _ => true
  | .chars [36] :: more | .chars [95] :: more => subset more
  | _ => false

private theorem closed (nt : NT) (ok : names.contains nt = true) (r : Rule)
    (mem : r ∈ productions c nt) : subset r.rhs = true := by
  suffices (productions c nt).all (fun a => subset a.rhs) = true from List.all_eq_true.mp this _ mem
  simp [names] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem consume (n : Nat) (ns : List Nat) (p : plain n = true) :
    protectedLength (n :: ns) ≤ protectedLength ns := by
  rw [protectedLength, ite_eq_left p]
  split <;> simp

private theorem safe (d : Derivation c (productions c) env atoms start finish)
    (good : subset atoms = true) :
    protectedLength (spelling start) ≤ protectedLength (spelling finish) := by
  induction d with
  | done => exact Nat.le_refl _
  | word | noLT | look | token | skip | take => simp [subset] at good
  | @char _ _ _ _ k p ok _ ih =>
    cases k <;> simp [subset] at good
    all_goals
      apply Nat.le_trans _ (ih good)
      apply consume
      simp [Class.accepts] at ok
      simp [plain,ok]
  | chars eq _ ih =>
    rw [show ∀ a b, spelling (a ++ b) = spelling a ++ spelling b by
      intros; simp [spelling],Ecma262.Grammar.spelling_of_input,eq]
    unfold subset at good
    split at good <;> first | contradiction | rename_i heq; cases heq
    · exact Nat.zero_le _
    all_goals apply Nat.le_trans _ (ih good); apply consume; rfl
  | @call _ _ _ args _ _ _ _ member _ _ _ _ sub next =>
    cases args <;> simp [subset] at good
    exact Nat.le_trans (sub (closed _ (by simpa using good.1) _ member)) (next good.2)

theorem maximal (chunk rest : Source)
    (ok : chunk.all (fun p => p.val != 92 && plain p.val) = true)
    (sep : ∃ u more, rest = u::more ∧ u.val ∈ separators)
    (other : Source) (lex : lexical c .IdentifierName (chunk ++ rest) other) :
    rest.length ≤ other.length := by
  obtain ⟨d⟩ := lex
  have bound := Nat.le_trans (safe d rfl) (bounded _)
  have eq : protectedLength ((chunk ++ rest).map Fin.val) = rest.length := by
    clear bound d
    induction chunk with
    | nil =>
      obtain ⟨u,us,rfl,h⟩ := sep
      have hx := List.all_eq_true.mp excluded _ h
      simp at hx
      simp [protectedLength,hx]
    | cons p ps ih =>
      simp only [List.all_cons,Bool.and_eq_true,bne_iff_ne] at ok
      simp only [List.cons_append,List.map_cons,protectedLength,ok.1.1,ok.1.2,↓reduceIte,ih ok.2]
  simpa only [Ecma262.Grammar.spelling_of_input,eq,List.length_map] using bound

private abbrev Matches (c : Config) (nt : NT) (part tail : Source) :=
  ∀ env, Derivation c (productions c) env [.call nt []] (input part ++ input tail) (input tail)

private def start (c : Config) (p : CodePoint) (tail : Source) (ok : ID_Start p.val = true) :
    Matches c .IdentifierName [p] tail := by
  intro env
  repeat refine Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .char ok .done

private def extend (p : CodePoint) (tail : Source) (ok : ID_Continue p.val = true)
    (previous : Matches c .IdentifierName ps (p :: tail)) :
    Matches c .IdentifierName (ps ++ [p]) tail := by
  intro env
  refine Derivation.call (part := input (ps ++ [p])) (ts := input tail)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  simp only [input,List.map_append,List.append_assoc]
  have sub := previous (bindArgs c env [])
  generalize eq : input ps ++ input (p :: tail) = whole at sub
  cases sub with
  | call rule enabled d check done =>
    cases done
    simp only [input,List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq ⊢
    rw [eq]
    refine .call rule enabled d check ?_
    repeat refine Derivation.call (part := input [p]) (ts := input tail)   (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .char ok .done

private theorem recognize (c : Config) (p : CodePoint) (ps tail : Source)
    (first : ID_Start p.val = true) (more : ps.all (fun q => ID_Continue q.val) = true) :
    lexical c .IdentifierName ((p :: ps) ++ tail) tail := by
  suffices Nonempty (Matches c .IdentifierName (p :: ps) tail) from by
    obtain ⟨d⟩ := this
    unfold lexical
    rw [show ∀ a b, input (a ++ b) = input a ++ input b by intros; simp [input]]
    exact ⟨d _⟩
  rw [← List.reverse_reverse ps] at more ⊢
  generalize ps.reverse = qs at more ⊢
  induction qs generalizing tail with
  | nil => exact ⟨start c p tail first⟩
  | cons q ps ih =>
    rw [List.reverse_cons] at more ⊢
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at more
    obtain ⟨d⟩ := ih (q :: tail) more.1
    exact ⟨extend q tail more.2 d⟩

theorem token (c : Config) (nt : NT) (p : CodePoint) (ps rest : Source)
    (rule : Rule.mk [] [.chars ((p :: ps).map Fin.val)] .always ∈ productions c nt)
    (first : ID_Start p.val = true)
    (more : ps.all (fun q => ID_Continue q.val) = true)
    (letters : (p :: ps).all (fun q => q.val != 92 && plain q.val) = true)
    (sep : ∃ u tail, rest = u :: tail ∧ u.val ∈ separators) :
    Nonempty (Parse c nt [] (input (p::ps))) ∧ lexical c .IdentifierName ((p::ps) ++ rest) rest ∧
    ∀ other, lexical c .IdentifierName ((p::ps) ++ rest) other → rest.length ≤ other.length := by
  refine ⟨?_,recognize c p ps rest first more,maximal _ _ letters sep⟩
  unfold Parse
  rw [← List.append_nil (input (p::ps))]
  exact ⟨Derivation.call rule (by simp) (.chars (ps := p::ps) rfl .done) rfl .done⟩

end Keyword

theorem true_token (rest : Source)
    (sep : ∃ u more, rest = u::more ∧ u.val ∈ [9,10,13,32,44,93,125,41,58,91,123,34]) :
    let chunk : Source := [116,114,117,101]
    Nonempty (Parse {} .BooleanLiteral [] (input chunk)) ∧
    lexical {} .IdentifierName (chunk ++ rest) rest ∧
    ∀ other, lexical {} .IdentifierName (chunk ++ rest) other → rest.length ≤ other.length :=
  Keyword.token {} .BooleanLiteral 116 [114,117,101] rest (.head _) rfl rfl rfl sep

theorem false_token (rest : Source)
    (sep : ∃ u more, rest = u::more ∧ u.val ∈ [9,10,13,32,44,93,125,41,58,91,123,34]) :
    let chunk : Source := [102,97,108,115,101]
    Nonempty (Parse {} .BooleanLiteral [] (input chunk)) ∧
    lexical {} .IdentifierName (chunk ++ rest) rest ∧
    ∀ other, lexical {} .IdentifierName (chunk ++ rest) other → rest.length ≤ other.length :=
  Keyword.token {} .BooleanLiteral 102 [97,108,115,101] rest (.tail _ (.head _)) rfl rfl rfl sep

theorem null_token (rest : Source)
    (sep : ∃ u more, rest = u::more ∧ u.val ∈ [9,10,13,32,44,93,125,41,58,91,123,34]) :
    let chunk : Source := [110,117,108,108]
    Nonempty (Parse {} .NullLiteral [] (input chunk)) ∧
    lexical {} .IdentifierName (chunk ++ rest) rest ∧
    ∀ other, lexical {} .IdentifierName (chunk ++ rest) other → rest.length ≤ other.length :=
  Keyword.token {} .NullLiteral 110 [117,108,108] rest (.head _) rfl rfl rfl sep

end Ecma262.Grammar.JSONScript
