module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Display

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed.Bound
open Grammar PatternGrammar AnnexAudit.Priority
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {ts rest : Grammar.Stream} {rhs : List Atom} {nt : NT} {r : Rule} {a : List Argument}

/-- Unlike the unquantified fragment, a following term can now contain
braces. Exclusions must use a local prefix or a bound on the endpoints
of the first ExtendedAtom. -/
def absent (w : Word) (rule : Rule) :=
  rule.conditions.contains (.UnicodeMode,true) || (starts rule.rhs).all (clash w)

theorem exclude {ps : Source} {tail : Grammar.Stream}
    (bad : absent (ps.map Fin.val) r) :
    ¬matchesRule grammar (productions grammar) env (input ps ++ tail) r := by
  rintro ⟨on,_,_,_,_,⟨d⟩⟩
  rcases Bool.or_eq_true_iff.mp bad with mode|h
  · exact Bool.noConfusion (on _ _ (List.contains_iff_mem.mp mode))
  obtain ⟨w,m,p⟩ := allows_iff.mp (begins d)
  have eq : spelling (input ps ++ tail) = ps.map Fin.val ++ spelling tail := by
    simp only [spelling,List.flatMap_append];exact congrArg (· ++ spelling tail) (spelled ps)
  rw [eq] at p
  exact compare_prefix (List.all_eq_true.mp h w m) p

theorem descend (ps : Source) (off : inactive a)
    (ok : Derives grammar env [.call nt a] (input ps ++ ts) rest) :
    ∃ r ∈ (productions grammar nt).filter (fun r => !(absent (ps.map Fin.val) r)),
      Derives grammar env r.rhs (input ps ++ ts) rest := by
  obtain ⟨d⟩ := ok
  generalize eq : input ps ++ ts = src at d
  cases d with
  | @call _ r _ _ _ _ _ _ mem on sub cond next =>
    cases next
    rw [binding off] at sub on
    have ev : Derives grammar env r.rhs (input ps ++ ts) rest := by rw [eq];exact ⟨sub⟩
    refine ⟨_,List.mem_filter.mpr ⟨mem,?_⟩,⟨sub⟩⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact fun bad => exclude (tail := ts) bad ⟨on,_,_,eq,cond,ev⟩

theorem one {n : Nat} (p : CodePoint)
    (ok : Derives grammar env [.chars [n]] (input [p] ++ ts) rest) : rest = ts := by
  obtain ⟨ps,e,h⟩ := Notation.chars_iff.mp ok
  rcases ps with _|⟨q,_|⟨r,rs⟩⟩ <;> simp [input] at h e
  exact e.2.symm

theorem source {p : CodePoint} (h : Derives grammar env [.call .SourceCharacter []]
    (input [p] ++ ts) rest) : rest = ts := by
  obtain ⟨r,_,mem,_,_,sub,_⟩ := Notation.alternative_iff.mp h
  change r ∈ rulesSourceCharacter at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨d⟩ := sub
  generalize eq : input [p] ++ ts = src at d
  cases d with
  | char _ next => cases next;exact (List.cons.inj eq).2.symm

theorem hex {p : CodePoint} (h : Derives grammar env [.call .HexDigit []]
    (input [p] ++ ts) rest) : rest = ts := by
  obtain ⟨r,_,mem,_,_,sub,_⟩ := Notation.alternative_iff.mp h
  have single : ∃ n, r.rhs = [.chars [n]] := by
    change r ∈ rulesHexDigit at mem
    simp only [rulesHexDigit,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨_,rfl⟩
  obtain ⟨_,eq⟩ := single
  rw [eq] at sub
  exact one p sub

theorem quad {p q u v : CodePoint} (h : Derives grammar env [.call .Hex4Digits []]
    (input [p,q,u,v] ++ ts) rest) : rest = ts := by
  obtain ⟨r,_,mem,_,_,sub,_⟩ := Notation.alternative_iff.mp h
  change r ∈ rulesHex4Digits at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp sub
  cases hex (p := p) (ts := input [q,u,v] ++ ts) a
  obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp b
  cases hex (p := q) (ts := input [u,v] ++ ts) a
  obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp b
  cases hex (p := u) (ts := input [v] ++ ts) a
  exact hex (p := v) (ts := ts) b

theorem identity (h : Derives grammar env [.call .IdentityEscape charArgs]
    (input [117] ++ ts) rest) : rest = ts := by
  obtain ⟨r,mem,sub⟩ := descend [117] rfl h
  change r ∈ [⟨[(.UnicodeMode,false)],[.call .SourceCharacterIdentityEscape named],.always⟩] at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨r,mem,body⟩ := descend [117] rfl sub
  change r ∈ rulesSourceCharacterIdentityEscape at mem
  simp only [rulesSourceCharacterIdentityEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> exact source body

theorem unicode {p q u v : CodePoint} (h : Derives grammar env [.call .RegExpUnicodeEscapeSequence single]
    (input [117,p,q,u,v] ++ ts) rest) : rest = ts := by
  obtain ⟨r,mem,sub⟩ := descend [117] rfl (ts := input [p,q,u,v] ++ ts) h
  change r ∈ [⟨[(.UnicodeMode,false)],[.chars [117],.call .Hex4Digits []],.always⟩] at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp sub
  cases one 117 a
  exact quad b

theorem escape {p q u v : CodePoint} (h : Derives grammar env [.call .AtomEscape atomArgs]
    (input [117,p,q,u,v] ++ ts) rest) :
    rest = input [p,q,u,v] ++ ts ∨ rest = ts := by
  obtain ⟨r,mem,sub⟩ := descend [117] rfl (ts := input [p,q,u,v] ++ ts) h
  change r ∈ [⟨[],[.call .CharacterEscape charArgs],.always⟩] at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨r,mem,body⟩ := descend [117] rfl sub
  change r ∈ [⟨[],[.call .RegExpUnicodeEscapeSequence single],.always⟩,
    ⟨[],[.call .IdentityEscape charArgs],.always⟩] at mem
  rcases List.mem_cons.mp mem with rfl|tail
  · exact .inr (unicode (p := p) (q := q) (u := u) (v := v) body)
  · obtain rfl := List.mem_singleton.mp tail
    exact .inl (identity body)


theorem look {b l} (d : Derives grammar env [.look b l] ts rest) : rest = ts := by
  obtain ⟨d⟩ := d
  cases d with | look _ n => cases n;rfl

/-- Even before applying recursive priority to a competing derivation,
a backslash followed by u and four points can consume only the first
point, the first two points, or all six. -/
theorem atom {p q u v : CodePoint} (h : Derives grammar env [.call .ExtendedAtom named]
    (input [92,117,p,q,u,v] ++ ts) rest) :
    rest = input [117,p,q,u,v] ++ ts ∨ rest = input [p,q,u,v] ++ ts ∨ rest = ts := by
  obtain ⟨r,mem,sub⟩ := descend [92,117] rfl (ts := input [p,q,u,v] ++ ts) h
  change r ∈ [⟨[],[.chars [92],.call .AtomEscape atomArgs],.always⟩,
    ⟨[],[.chars [92],.look true [[.word [[99]]]]],.always⟩,
    ⟨[],[.call .ExtendedPatternCharacter []],.always⟩] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp sub
    cases one 92 (ts := input [117,p,q,u,v] ++ ts) a
    exact .inr (escape b)
  · obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp sub
    cases one 92 (ts := input [117,p,q,u,v] ++ ts) a
    exact .inl (look b)
  · obtain ⟨r,mem,b⟩ := descend [92] rfl (ts := input [117,p,q,u,v] ++ ts) sub
    change r ∈ rulesExtendedPatternCharacter at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .inl (source b)

theorem no_quant {p : CodePoint} (h : p.val ∉ [42,43,63,123])
    (d : Derives grammar env [.call .Quantifier []] (input [p] ++ ts) rest) : False := by
  obtain ⟨d⟩ := d
  obtain ⟨w,mem,xs,eq⟩ := allows_iff.mp (begins d)
  change w ∈ [[42],[43],[63],[123]] at mem
  change w ++ xs = p.val :: spelling ts at eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> simp at eq <;> simp [eq.1.symm] at h

theorem no_term (tail : Grammar.Stream) :
    ¬matchesRule grammar (productions grammar) env
      (input [92,117,50,48,50,56,92] ++ tail) rulesTerm_B[5] := by
  rintro ⟨_,_,_,_,_,d⟩
  change Derives grammar env [.call .ExtendedAtom named,.call .Quantifier []] _ _ at d
  obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp d
  rcases atom (p := 50) (q := 48) (u := 50) (v := 56) (ts := input [92] ++ tail) a with rfl|rfl|rfl
  · exact no_quant (p := 117) (ts := input [50,48,50,56,92] ++ tail) (by decide) b
  · exact no_quant (p := 50) (ts := input [48,50,56,92] ++ tail) (by decide) b
  · exact no_quant (p := 92) (ts := tail) (by decide) b

theorem first_term (tail : Grammar.Stream) :
    firstMatch grammar (productions grammar) env .Term
      (input [92,117,50,48,50,56,92] ++ tail) rulesTerm_B[6] := by
  intro _
  refine ⟨rulesTerm_B.take 6,[],rfl,?_⟩
  intro prior mem
  have earlier : prior ∈ rulesTerm_B.take 5 ∨ prior = rulesTerm_B[5] := by
    change prior ∈ rulesTerm_B.take 5 ++ [rulesTerm_B[5]] at mem
    simpa only [List.mem_append,List.mem_singleton] using mem
  rcases earlier with old|rfl
  · exact exclude (List.all_eq_true.mp (show (rulesTerm_B.take 5).all
      (absent (([92,117,50,48,50,56,92] : Source).map Fin.val)) from rfl) prior old)
  · exact no_term tail

end Ecma262.RegExp.Reader.Respell.AnnexMixed.Bound
