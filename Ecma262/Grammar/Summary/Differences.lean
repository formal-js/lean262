module

public import Ecma262.Grammar.Summary.Transport

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Summary
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {c : Config} {n : NT} {args : List Argument} {ts rest : Stream}

/-- In the main grammar the only *nonempty* productions absent from
the index occur in the definition of Function.prototype.toString. -/
theorem outside_main (off : c.annexB = false) (n : NT) :
    (listed n = false ∧ productions c n ≠ []) ↔
      n = .NativeFunction ∨ n = .NativeFunctionAccessor := by
  rw [←native]
  constructor
  · rintro ⟨missing,present⟩
    have absent : rows n = [] := by
      have eq := nonempty n
      rw [missing] at eq
      simpa using eq
    by_cases notNative : (change n).scope = .native
    · exact notNative
    have eq := (same c n).mpr (by
      cases h : (change n).scope <;> first | contradiction | simp [Scope.active,off])
    exact False.elim (present (eq.trans absent))
  · intro h
    rcases (native n).mp h with rfl|rfl <;> exact ⟨rfl,by intro bad; cases bad⟩

theorem no_goal (missing : listed n = false) : ¬Nonempty (Goal c n args ts) := by
  rintro ⟨d⟩
  have absent := nonempty n
  rw [missing] at absent
  have no : rows n = [] := by simpa using absent
  cases d with
  | call mem => rw [no] at mem; contradiction

def nativeWords : Stream :=
  [{text := [102,117,110,99,116,105,111,110]}, {text := [40]}, {text := [41]},
   {text := [123]}, {text := [91]}, {text := [110,97,116,105,118,101]},
   {text := [99,111,100,101],leading := [32]}, {text := [93]}, {text := [125]}]

theorem native_goal (c : Config) :
    Nonempty (Parse c .NativeFunction [] nativeWords) ∧
    ¬Nonempty (Goal c .NativeFunction [] nativeWords) := by
  refine ⟨⟨.call (part := nativeWords) (ts := []) (.head _) (by simp) ?_ rfl .done⟩,no_goal rfl⟩
  exact .word rfl (.skip (.skip (.word rfl
    (.call (part := []) (ts := nativeWords.drop 2) (.head _) (by simp) .done rfl
      (.word rfl (.word rfl (.word rfl (.word rfl (.word rfl (.word rfl (.word rfl .done)))))))))))

private theorem slash {g : NT → List Rule} {ρ : Env} {body : List Atom} {ws : List Nat}
    (d : Derivation c g ρ (.chars (47 :: ws) :: body) ts rest) :
    ∃ suffix, ts = input [47] ++ suffix := by
  cases d with
  | @chars _ _ _ _ _ ps eq _ =>
    cases ps with
    | nil => contradiction
    | cons a ps =>
      have h := (List.cons.inj eq).1
      have e : a = 47 := Fin.ext h
      subst a
      exact ⟨_,rfl⟩

private theorem slash_rule {g : NT → List Rule} {ρ : Env} {ws : List Nat} {body : List Atom}
    (d : Derivation c g ρ [.call n []] ts rest)
    (rule : g n = [⟨[],.chars (47 :: ws) :: body,.always⟩]) :
    ∃ suffix, ts = input [47] ++ suffix := by
  cases d with
  | call hit _ inner _ _ =>
    rw [rule] at hit
    cases List.mem_singleton.mp hit
    exact slash inner

private theorem ordinary {g : NT → List Rule} {ρ : Env}
    (d : Derivation c g ρ [.call .Comment []] ts rest)
    (a : g .Comment = rulesComment) (b : g .SingleLineComment = rulesSingleLineComment)
    (f : g .MultiLineComment = rulesMultiLineComment) :
    ∃ suffix, ts = input [47] ++ suffix := by
  cases d with
  | call mem _ sub _ _ =>
    rw [a] at mem
    simp only [rulesComment,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact slash_rule sub f
    · exact slash_rule sub b

def opening := input [60,33,45,45]

/-- Even at a listed goal the Annex B override can recognize new text.
Here the first four source code points form an HTML-like line comment. -/
theorem opening_comment (c : Config) :
    (Nonempty (Parse c .Comment [] opening) ↔ c.annexB = true ∧ c.moduleGoal = false) ∧
    ¬Nonempty (Goal c .Comment [] opening) := by
  have no : ¬∃ suffix, opening = input [47] ++ suffix := by
    rintro ⟨suffix,eq⟩
    cases eq
  refine ⟨⟨?_,?_⟩,fun ⟨d⟩ => no (ordinary d rfl rfl rfl)⟩
  · rintro ⟨d⟩
    by_cases h : c.annexB && !c.moduleGoal
    · simpa using h
    · have a : productions c .Comment = rulesComment := ite_eq_right h
      have b : productions c .MultiLineComment = rulesMultiLineComment := ite_eq_right h
      exact False.elim (no (ordinary d a rfl b))
  · rintro ⟨web,script⟩
    have h : (c.annexB && !c.moduleGoal) = true := by rw [web,script]; rfl
    have a : productions c .Comment = rulesComment_B := ite_eq_left h
    have b : productions c .SingleLineHTMLOpenComment = rulesSingleLineHTMLOpenComment :=
      ite_eq_left h
    refine ⟨.call (part := opening) (ts := []) (r := ⟨[],[.call .SingleLineHTMLOpenComment []],.always⟩)
      (by rw [a]; exact .tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done⟩
    exact .call (part := opening) (ts := []) (r := ⟨[],[.chars [60,33,45,45],
      .opt (.call .SingleLineCommentChars [])],.always⟩) (by rw [b]; exact .head _)
      (by simp) (.chars (ps := [60,33,45,45]) (ts := []) rfl (.skip .done)) rfl .done

end Ecma262.Grammar.Summary
