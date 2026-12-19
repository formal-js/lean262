module

public import Ecma262.Grammar.TriviaAudit.Lines

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

theorem singleChar : lexical c .SingleLineCommentChar src rest ↔
    ∃ p, src = p :: rest ∧ ¬ Line p := by
  rw [exclude (words := [[10],[13],[8232],[8233]]) rfl]
  apply exists_congr; intro q
  rw [line_iff]; simp

theorem single_chars :
    Reads c [.opt (.call .SingleLineCommentChars [])] src rest ↔
      ∃ chunk, src = chunk ++ rest ∧ containsLT chunk = false := by
  induction src with
  | nil =>
    rw [optional]
    constructor
    · rintro (rfl|read)
      · exact ⟨[],rfl,rfl⟩
      · obtain ⟨_,fst,_⟩ := (seq _).mp
          ((singleton (nt := .SingleLineCommentChars)
            (body := [.call .SingleLineCommentChar [],.opt (.call .SingleLineCommentChars [])]) rfl).mp read)
        obtain ⟨_,bad,_⟩ := singleChar.mp fst
        contradiction
    · rintro ⟨_|⟨_,_⟩,eq,_⟩ <;> first | contradiction | exact .inl eq
  | cons p src ih =>
    rw [optional]
    change (_ ∨ lexical c .SingleLineCommentChars _ _) ↔ _
    rw [singleton (body := [.call .SingleLineCommentChar [],.opt (.call .SingleLineCommentChars [])]) rfl,seq]
    constructor
    · rintro (eq|⟨mid,fst,later⟩)
      · exact ⟨[],eq,rfl⟩
      obtain ⟨q,eq,no⟩ := singleChar.mp fst
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      obtain ⟨chunk,rfl,clean⟩ := ih.mp later
      exact ⟨_::chunk,rfl,by rw [cons,clean,Bool.or_false];exact Bool.eq_false_iff.mpr (fun h => no (point.mp h))⟩
    · rintro ⟨_|⟨q,chunk⟩,eq,clean⟩
      · exact .inl eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      rw [cons,Bool.or_eq_false_iff] at clean
      exact .inr ⟨_,singleChar.mpr ⟨_,rfl,fun hit => Bool.false_ne_true
        (clean.1.symm.trans (point.mpr hit))⟩,ih.mpr ⟨_,rfl,clean.2⟩⟩

/-- Both markers use exactly the same tail language. A grammatical
prefix may stop short of the end of the line. Longest excludes that
possibility when scanning. -/
private theorem marked (marker : Source)
    (eq : productions c nt = [⟨[],[.chars (marker.map Fin.val),
      .opt (.call .SingleLineCommentChars [])],.always⟩]) :
    lexical c nt src rest ↔
      ∃ text, src = marker ++ (text ++ rest) ∧ containsLT text = false := by
  rw [singleton eq,seq]
  constructor
  · rintro ⟨mid,start,more⟩
    obtain ⟨text,h,clean⟩ := single_chars.mp more
    exact ⟨_,by rw [(fixed marker).mp start,h],clean⟩
  · rintro ⟨text,rfl,clean⟩
    exact ⟨_,(fixed marker).mpr rfl,single_chars.mpr ⟨text,rfl,clean⟩⟩

theorem single : lexical c .SingleLineComment src rest ↔
    ∃ text, src = 47::47::(text ++ rest) ∧ containsLT text = false :=
  marked [47,47] rfl

theorem hashbang : lexical c .HashbangComment src rest ↔
    ∃ text, src = 35::33::(text ++ rest) ∧ containsLT text = false :=
  marked [35,33] rfl

theorem comment (h : lexical c .SingleLineComment src rest) : lexical c .Comment src rest := by
  have member : ⟨[],[.call .SingleLineComment []],.always⟩ ∈ productions c .Comment := by
    change _ ∈ (if c.annexB && !c.moduleGoal then rulesComment_B else rulesComment)
    split <;> exact .tail _ (.head _)
  have ⟨part,e⟩ := suffix (body := [.call .SingleLineComment []]) h
  exact Notation.alternative_iff.mpr ⟨_,input part,member,by rw [e];exact List.map_append,rfl,h,rfl⟩

theorem goal_comment (g : Goal) (h : lexical c .Comment src rest) : lexical c g.nt src rest := by
  have member : ⟨[],[.call .Comment []],.always⟩ ∈ productions c g.nt := by
    cases g <;> try exact .tail _ (.tail _ (.head _))
    change _ ∈ (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
      else rulesInputElementHashbangOrRegExp)
    split <;> exact .tail _ (.tail _ (.head _))
  have ⟨part,e⟩ := suffix (body := [.call .Comment []]) h
  exact Notation.alternative_iff.mpr ⟨_,input part,member,by rw [e];exact List.map_append,rfl,h,rfl⟩

theorem goal_hashbang (h : lexical c .HashbangComment src rest) :
    lexical c Goal.initial.nt src rest := by
  have member : ⟨[],[.call .HashbangComment []],.always⟩ ∈ productions c Goal.initial.nt := by
    change _ ∈ (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
      else rulesInputElementHashbangOrRegExp)
    split <;> exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have ⟨part,e⟩ := suffix (body := [.call .HashbangComment []]) h
  exact Notation.alternative_iff.mpr ⟨_,input part,member,by rw [e];exact List.map_append,rfl,h,rfl⟩

def EndLine : Source → Prop
  | [] => True
  | p :: _ => Line p

private theorem maximal (h : Longest c g src chunk rest) (beginning : Source)
    (read : ∀ text next, src = beginning ++ (text ++ next) → containsLT text = false →
      lexical c g.nt src next)
    (matchText : ∃ text, src = beginning ++ (text ++ rest) ∧ containsLT text = false) :
    EndLine rest := by
  obtain ⟨text,eq,clean⟩ := matchText
  cases rest with
  | nil => trivial
  | cons p ps =>
    change Line p
    apply Classical.byContradiction; intro bad
    have off : containsLT [p] = false := Bool.eq_false_iff.mpr (fun h => bad (point.mp h))
    have larger := read (text ++ [p]) ps (by simpa using eq) (by rw [append,clean,off]; rfl)
    exact False.elim (Nat.not_succ_le_self _ (h.maximal ps larger))

theorem single_end (h : Longest c g src chunk rest)
    (read : lexical c .SingleLineComment src rest) : EndLine rest :=
  maximal h [47,47] (fun text _ eq no => goal_comment g (comment (single.mpr ⟨text,eq,no⟩)))
    (single.mp read)

theorem hashbang_end (h : Longest c .initial src chunk rest)
    (read : lexical c .HashbangComment src rest) : EndLine rest :=
  maximal h [35,33] (fun text _ eq no => goal_hashbang (hashbang.mpr ⟨text,eq,no⟩))
    (hashbang.mp read)

end Ecma262.Grammar.TriviaAudit
