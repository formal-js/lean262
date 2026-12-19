module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteClassRules

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

/-- Test only the absence of raw line terminators in CharacterClass
spans. Neither slash positions nor the class nesting depth are tested. -/
def classesClean (node : Node) : Bool :=
  node.fold fun n cs =>
    (n.symbol != some .CharacterClass ||
      n.text.all (fun p => ![10,13,8232,8233].contains p)) && cs.all id

theorem clean_iff (node : Node) : classesClean node = true ↔
    (node.symbol = some .CharacterClass → NoBreak node.text) ∧
    node.children.all classesClean = true := by
  unfold classesClean
  rw [folded]
  by_cases h : node.symbol = some .CharacterClass <;> simp [h,NoBreak]

variable {c : Config} {ρ : Env} {body : List Atom} {ts rest : Grammar.Stream}
    {src : Source} {k : Context} {x : Node}

private theorem clean_match (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (safe : body.all safeAtom) :
    d.forest.all intact = true ↔ d.forest.all classesClean = true := by
  induction d with
  | done => rfl
  | noLT | token | word => contradiction
  | skip _ ih | look _ _ ih => exact ih (Bool.and_eq_true_iff.mp safe).2
  | take _ ih => exact ih safe
  | chars _ _ ih | char _ _ ih =>
    rw [Derivation.forest,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,
      intact_iff,clean_iff,ih (Bool.and_eq_true_iff.mp safe).2]
    simp [Node.symbol,Node.children]
  | @call nt r _ _ part _ _ _ mem on sub guard tail first second =>
    obtain ⟨active,after⟩ := Bool.and_eq_true_iff.mp safe
    have known : role nt ≠ .unknown := by simpa [safeAtom] using active
    rw [Derivation.forest,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,
      intact_iff,clean_iff,second after,Node.children,first (safe_rule main known mem)]
    simp only [Node.symbol,Option.some.injEq,Node.text,Node.span]
    by_cases h : nt = .CharacterClass
    · subst nt
      have step : good .outside (spelling part) = true ↔ NoBreak (spelling part) := by
        refine ⟨noBreak_of_good,fun clean => ?_⟩
        have same := List.append_cancel_right sub.forest_span
        rw [← same] at clean guard ⊢
        have route : Classes.follows [.outside] r.rhs .outside := by
          change _ ∈ rulesCharacterClass at mem
          rcases List.mem_cons.mp mem with rfl|last
          · rfl
          cases List.mem_singleton.mp last;rfl
        exact (Classes.sound main sub route clean).1
      rw [step]
    simp [h]

theorem class_criterion (yes : accepted k.annex k.unicode k.sets true src x) :
    intact x = true ↔ classesClean x = true := by
  obtain ⟨_,d,_,rfl,_⟩ := yes
  have eq := clean_match (c := cfgN k _) k.main d rfl
  rw [root_forest] at eq
  simpa using eq



/-- A sufficient input-only criterion. This includes every source with
no raw line break, every source with no opening bracket, and sources
where line breaks all precede the first or follow the last bracket.
The exact syntactic criterion also permits breaks between classes. -/
def Between (source : List Nat) :=
  ∀ pre mid post, source = pre ++ 91 :: (mid ++ 93 :: post) → NoBreak mid

theorem Between.noBreak {ns : List Nat} (h : NoBreak ns) : Between ns := by
  rintro pre mid post rfl n m
  exact h n (List.mem_append_right _ (.tail _ (List.mem_append_left _ m)))

theorem Between.noLeft {ns : List Nat} (h : 91 ∉ ns) : Between ns := by
  rintro pre mid post rfl
  exact (h (List.mem_append_right _ (.head _))).elim

theorem Between.split {xs ys : List Nat} (h : Between (xs ++ ys)) :
    Between xs ∧ Between ys := by
  constructor
  · rintro pre mid post rfl
    exact h pre mid (post ++ ys) (by simp [List.append_assoc])
  · rintro pre mid post rfl
    exact h (xs ++ pre) mid post (List.append_assoc ..).symm

private theorem class_shape {r : Rule} {part : Grammar.Stream} (mem : r ∈ rulesCharacterClass)
    (d : Chart.D c ρ r.rhs (part ++ ts) ts) :
    ∃ mid, spelling part = 91 :: (mid ++ [93]) := by
  rw [← List.append_cancel_right d.forest_span]
  generalize part ++ ts = start at d
  simp only [rulesCharacterClass,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · cases d with
    | chars start d =>
      cases d with
      | look _ d =>
        cases d with
        | call _ _ _ _ d =>
          cases d with
          | chars last d =>
            cases d
            simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
            rw [Ecma262.Grammar.spelling_append,Ecma262.Grammar.spelling_append,AnnexAudit.Priority.spelled,AnnexAudit.Priority.spelled,start,last]
            exact ⟨_,rfl⟩
  · cases d with
    | chars start d =>
      cases d with
      | call _ _ _ _ d =>
        cases d with
        | chars last d =>
          cases d
          simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
          rw [Ecma262.Grammar.spelling_append,Ecma262.Grammar.spelling_append,AnnexAudit.Priority.spelled,AnnexAudit.Priority.spelled,start,last]
          exact ⟨94 :: _,rfl⟩



private theorem from_input (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (safe : body.all safeAtom)
    (inputOk : Between (spelling ts)) : d.forest.all classesClean = true := by
  induction d with
  | done => rfl
  | noLT | token | word => contradiction
  | skip _ ih | look _ _ ih => exact ih (Bool.and_eq_true_iff.mp safe).2 inputOk
  | take _ ih => exact ih safe inputOk
  | chars _ next ih | char _ next ih =>
    obtain ⟨_,after⟩ := Bool.and_eq_true_iff.mp safe
    rw [Derivation.forest,List.all_cons,Bool.and_eq_true]
    refine ⟨(clean_iff _).mpr ⟨by intro h;contradiction,rfl⟩,ih after ?_⟩
    first
    | exact (Between.split (by rw [←Ecma262.Grammar.spelling_append];exact inputOk)).2
    | rename_i _ _ _ _ p _ _; exact (Between.split (xs := spelling (input [p])) (by rw [←Ecma262.Grammar.spelling_append];exact inputOk)).2
  | @call nt r _ _ part _ _ _ mem on sub guard tail first second =>
    obtain ⟨active,after⟩ := Bool.and_eq_true_iff.mp safe
    have known : role nt ≠ .unknown := by simpa [safeAtom] using active
    have both := Between.split (show Between (spelling part ++ _) by rw [←Ecma262.Grammar.spelling_append];exact inputOk)
    rw [Derivation.forest,List.all_cons,Bool.and_eq_true]
    refine ⟨(clean_iff _).mpr ⟨?_,first (safe_rule main known mem) inputOk⟩,second after both.2⟩
    intro tag
    have e : nt = .CharacterClass := Option.some.inj tag
    subst nt
    obtain ⟨mid,eq⟩ := class_shape mem sub
    have clean := both.1 [] mid [] eq
    change NoBreak (spelling part)
    rw [eq]
    intro p m
    rcases List.mem_cons.mp m with rfl|m
    · decide
    rcases List.mem_append.mp m with m|m
    · exact clean p m
    cases List.mem_singleton.mp m;decide

theorem Between.clean (yes : accepted k.annex k.unicode k.sets true src x)
    (h : Between (src.map Fin.val)) : classesClean x = true := by
  obtain ⟨_,d,_,rfl,_⟩ := yes
  have ok := from_input (c := cfgN k _) k.main d rfl (by rw [AnnexAudit.Priority.spelled];exact h)
  rw [root_forest] at ok
  simpa using ok

end Ecma262.RegExp.Reader.EscapedRewrite
