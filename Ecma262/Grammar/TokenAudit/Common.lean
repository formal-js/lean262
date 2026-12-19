module

public import Ecma262.Grammar.Notation.Lookahead

@[expose] public section

/-! §12.6 Tokens. Decomposition at an arbitrary suffix, including lexical
goal changes, the initial hashbang alternative and Annex B HTML comments. -/

namespace Ecma262.Grammar.TokenAudit

open Notation
variable {c : Config} {g : Goal} {src chunk rest : Source} {nt : NT}

def common : List NT :=
  [.IdentifierName,.PrivateIdentifier,.Punctuator,.NumericLiteral,.StringLiteral,.Template]

def extra : Goal → List NT
  | .initial => [.RegularExpressionLiteral]
  | .div => [.DivPunctuator,.RightBracePunctuator]
  | .regexp => [.RightBracePunctuator,.RegularExpressionLiteral]
  | .regexpOrTail => [.RegularExpressionLiteral,.TemplateSubstitutionTail]
  | .divOrTail => [.DivPunctuator,.TemplateSubstitutionTail]

def alternatives (c : Config) (g : Goal) : List NT :=
  [.WhiteSpace,.LineTerminator,.Comment,.CommonToken] ++
    (if g = .initial then [.HashbangComment] else []) ++ extra g ++
    (if g = .initial ∧ (c.annexB && !c.moduleGoal) then [.HTMLCloseComment] else [])

def branch (n : NT) : Rule := ⟨[],[.call n []],.always⟩

theorem branches {ns : List NT} (eq : productions c nt = ns.map branch) :
    lexical c nt src rest ↔ ∃ n ∈ ns, lexical c n src rest := by
  unfold lexical
  rw [alternative_iff,eq]
  constructor
  · rintro ⟨_,_,mem,_,_,sub,_⟩
    obtain ⟨n,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨n,m,sub⟩
  · rintro ⟨n,m,⟨d⟩⟩
    obtain ⟨part,h⟩ := d.suffix
    exact ⟨_,part,List.mem_map.mpr ⟨n,m,rfl⟩,h,rfl,⟨d⟩,rfl⟩

theorem common_iff : lexical c .CommonToken src rest ↔
    ∃ n ∈ common, lexical c n src rest := branches rfl

theorem goal_iff : lexical c g.nt src rest ↔
    ∃ n ∈ alternatives c g, lexical c n src rest := by
  apply branches
  cases g with
  | initial =>
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    unfold alternatives
    split <;> rename_i h <;> simp only [h,true_and,ite_true] <;> rfl
  | _ => rfl

theorem token_iff (keep : ¬trivia c src rest) : lexical c g.nt src rest ↔
    ∃ n ∈ common ++ extra g, lexical c n src rest := by
  rw [goal_iff]
  simp only [alternatives,List.mem_append,List.mem_cons,List.not_mem_nil]
  constructor
  · rintro ⟨n,(((h|h)|h)|h),d⟩
    · rcases h with rfl | rfl | rfl | rfl | h
      · exact (keep (.inl d)).elim
      · exact (keep (.inr (.inl d))).elim
      · exact (keep (.inr (.inr (.inl d)))).elim
      · obtain ⟨i,m,p⟩ := common_iff.mp d
        exact ⟨i,.inl m,p⟩
      · contradiction
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        exact (keep (.inr (.inr (.inr (.inl d))))).elim
      · contradiction
    · exact ⟨n,.inr h,d⟩
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        exact (keep (.inr (.inr (.inr (.inr d))))).elim
      · contradiction
  · rintro ⟨n,h|h,d⟩
    · exact ⟨.CommonToken,.inl (.inl (.inl (.inr (.inr (.inr (.inl rfl)))))),
        common_iff.mpr ⟨n,h,d⟩⟩
    · exact ⟨n,.inl (.inr h),d⟩

/-- Every emitted token has a category at its actual scan position. This
keeps the original suffix, which matters for punctuation lookahead. -/
theorem scan_category {first pending goals tokens} {t : Token}
    (scan : Scan c first pending goals src tokens) (mem : t ∈ tokens) :
    ∃ (before after : Source) (goal : Goal) (n : NT), src = before ++ t.text ++ after ∧
      n ∈ common ++ extra goal ∧ lexical c n (t.text ++ after) after ∧
      Longest c goal (t.text ++ after) t.text after ∧ ¬trivia c (t.text ++ after) after := by
  induction scan with
  | endOfInput => contradiction
  | @discard _ _ _ _ x _ _ _ _ step _ _ ih =>
    obtain ⟨l,r,g,i,e,h⟩ := ih mem
    exact ⟨x ++ l,r,g,i,by rw [step.parts,e]; simp [List.append_assoc],h⟩
  | @emit _ _ _ _ x _ _ _ _ step keep _ ih =>
    rcases List.mem_cons.mp mem with rfl|next
    · obtain ⟨i,h,d⟩ := (token_iff keep).mp step.recognized
      rw [step.parts] at d keep
      have e := step.parts
      rw [e] at step
      exact ⟨[],_,_,i,e,h,d,step,keep⟩
    · obtain ⟨l,r,g,i,e,h⟩ := ih next
      exact ⟨x ++ l,r,g,i,by rw [step.parts,e]; simp [List.append_assoc],h⟩

end Ecma262.Grammar.TokenAudit
