module

public import Ecma262.Grammar.TriviaAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.HTMLComments
open TriviaAudit FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

/-- Annex B extensions are disabled for the Module lexical goal,
including calls nested in other lexical productions. -/
def additions : List NT :=
  [.FirstCommentLine,.SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,
   .SingleLineDelimitedComment,.HTMLCloseComment,.SingleLineDelimitedCommentChars,
   .SingleLineNotAsteriskChar,.SingleLinePostAsteriskCommentChars,
   .SingleLineNotForwardSlashOrAsteriskChar,.WhiteSpaceSequence,
   .SingleLineDelimitedCommentSequence]

theorem disabled (ordinary : ¬Web c) (m : nt ∈ additions) : ¬lexical c nt src rest := by
  have all : additions.all (fun k => (productions c k).isEmpty) = true := by
    rcases c with ⟨a,b,_⟩
    cases a <;> cases b <;> first | contradiction | rfl
  have empty := List.isEmpty_iff.mp (List.all_eq_true.mp all _ m)
  intro h
  obtain ⟨_,_,mem,_⟩ := Notation.alternative_iff.mp h
  rw [empty] at mem
  contradiction

theorem module_disabled (moduleGoal : c.moduleGoal = true) (m : nt ∈ additions) :
    ¬lexical c nt src rest := disabled (by simp [Web,moduleGoal]) m

theorem single_text :
    Reads c [.opt (.call .SingleLineCommentChars [])] src rest ↔
      ∃ text, src = text ++ rest ∧ containsLT text = false := Ecma262.Grammar.TriviaAudit.single_chars

theorem opening (web : Web c) :
    lexical c .SingleLineHTMLOpenComment src rest ↔
      ∃ text, src = [60,33,45,45] ++ (text ++ rest) ∧ containsLT text = false := by
  have grammar : productions c .SingleLineHTMLOpenComment = rulesSingleLineHTMLOpenComment := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold rulesSingleLineHTMLOpenComment at grammar
  rw [singleton grammar,seq]
  constructor
  · rintro ⟨mid,first,last⟩
    obtain ⟨text,eq,clean⟩ := single_text.mp last
    exact ⟨text,by rw [(fixed [60,33,45,45]).mp first,eq],clean⟩
  · rintro ⟨text,rfl,clean⟩
    exact ⟨_,(fixed [60,33,45,45]).mpr rfl,single_text.mpr ⟨_,rfl,clean⟩⟩

private theorem space : lexical c .WhiteSpace src rest ↔ ∃ p, src = p :: rest ∧ White p := by
  cases src with
  | nil =>
    constructor
    · intro h
      obtain ⟨r,_,mem,_,_,⟨d⟩,_⟩ := Notation.alternative_iff.mp h
      change r ∈ rulesWhiteSpace at mem
      simp only [rulesWhiteSpace,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl
      · have bad := (fixed [9]).mp ⟨d⟩; contradiction
      · have bad := (fixed [11]).mp ⟨d⟩; contradiction
      · have bad := (fixed [12]).mp ⟨d⟩; contradiction
      · have bad := (fixed [65279]).mp ⟨d⟩; contradiction
      · cases d
    · rintro ⟨_,bad,_⟩; contradiction
  | cons p ps => simp [white_lexical,eq_comm,and_assoc,and_comm]

theorem spaces (web : Web c) :
    Reads c [.opt (.call .WhiteSpaceSequence [])] src rest ↔
      ∃ text, src = text ++ rest ∧ ∀ p ∈ text, White p := by
  have grammar : productions c .WhiteSpaceSequence = rulesWhiteSpaceSequence := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold rulesWhiteSpaceSequence at grammar
  induction src with
  | nil =>
    rw [optional]
    change (_ ∨ lexical c .WhiteSpaceSequence _ _) ↔ _
    rw [singleton grammar,seq]
    constructor
    · rintro (rfl|⟨mid,read,_⟩)
      · exact ⟨[],rfl,by simp⟩
      · obtain ⟨_,bad,_⟩ := space.mp read; contradiction
    · rintro ⟨_|⟨_,_⟩,eq,_⟩ <;> first | contradiction | exact .inl eq
  | cons p src ih =>
    rw [optional]
    change (_ ∨ lexical c .WhiteSpaceSequence _ _) ↔ _
    rw [singleton grammar,seq]
    constructor
    · rintro (eq|⟨mid,read,later⟩)
      · exact ⟨[],eq,by simp⟩
      obtain ⟨q,eq,w⟩ := space.mp read
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      obtain ⟨text,rfl,ws⟩ := ih.mp later
      exact ⟨_::text,rfl,List.forall_mem_cons.mpr ⟨w,ws⟩⟩
    · rintro ⟨_|⟨q,text⟩,eq,ws⟩
      · exact .inl eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      obtain ⟨w,more⟩ := List.forall_mem_cons.mp ws
      exact .inr ⟨_,space.mpr ⟨_,rfl,w⟩,ih.mpr ⟨_,rfl,more⟩⟩

end Ecma262.Grammar.HTMLComments
