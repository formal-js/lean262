import Ecma262.Grammar.TriviaAudit
import Ecma262.Grammar.Chart.LexicalTotal
import Checks.ASIExamples

namespace Checks.TriviaAudit
open Ecma262 Grammar Grammar.ASI Grammar.TriviaAudit Chart
open Checks.ASI.SourceCheck (Name longer letter punctuation)
open Checks.ASIExamples (ret retArgs Part)

set_option maxRecDepth 12288
set_option maxHeartbeats 2400000

theorem crlf (c : Config) (tail : Source) :
    lexical c .LineTerminator (13::10::tail) (10::tail) ∧
    ¬lexical c .LineTerminatorSequence (13::10::tail) (10::tail) ∧
    lexical c .LineTerminatorSequence (13::10::tail) tail := by
  refine ⟨line.mpr ⟨13,rfl,by decide⟩,?_,TriviaAudit.sequence.mpr (.inr rfl)⟩
  rw [TriviaAudit.sequence]
  simp

theorem no_bom_hash {args : List Argument} :
    ¬ Lexed {} goal args [] true [] gs (65279::35::33::src) ts marks :=
  no_hash_after_white (.inr (.inr (.inr (.inl rfl)))) (by intro h; contradiction)

theorem hashbang (args : List Argument) :
    ∃ gs, Lexed {} goal args [] true [] gs [35,33,120] [] [] := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context {} goal args [] true
  exact ⟨[(r,t)],(hashbang_asi (chunk := [120]) (rest := []) rfl trivial).mpr
    ⟨ctx,.eof (.inl rfl)⟩⟩

theorem delimiters :
    Open [47,42,97,42,42] ∧ ¬Open [47,42,97,42,47] := by
  constructor
  · intro left right bad
    rcases left with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at bad
  · exact fun h => h [47,42,97] [] rfl

theorem nonnested (g : Goal) :
    Longest {} g [47,42,47,42,97,42,42,42,47,42,47]
      [47,42,47,42,97,42,42,42,47] [42,47] :=
  multi_longest (by intro h; contradiction) delimiters.1

theorem web_comment :
    lexical {annexB := true} .SingleLineDelimitedComment [47,42,42,47] [] ∧
    ¬lexical {annexB := true} .MultiLineComment [47,42,42,47] [] ∧
    lexical {annexB := true} .MultiLineComment [47,42,10,42,47] [] := by
  have clear : Open [] := by intro left right h; cases left <;> contradiction
  refine ⟨(flat (c := {annexB := true}) rfl).mpr ⟨[],rfl,rfl,clear⟩,?_,
    (web_multi (c := {annexB := true}) rfl).mpr ⟨[],10,[],[],rfl,clear,rfl,by decide,clear,.inl rfl⟩⟩
  intro hit
  exact Bool.false_ne_true (web_line (c := {annexB := true}) (chunk := [47,42,42,47]) (rest := []) rfl hit)

/- A function statement list containing `return /*…*/a`. -/
private def excluded : List NT :=
  [.WhiteSpace,.LineTerminator,.LineTerminatorSequence,.Comment,.HashbangComment,
   .MultiLineComment,.SingleLineComment,.HTMLCloseComment,.NumericLiteral,.DecimalLiteral,
   .NonDecimalIntegerLiteral,.DecimalBigIntegerLiteral,.LegacyOctalIntegerLiteral,
   .DecimalIntegerLiteral,.BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.DecimalDigit,.NonZeroDigit,.StringLiteral,.Template,
   .NoSubstitutionTemplate,.TemplateHead,.RegularExpressionLiteral,.TemplateSubstitutionTail,
   .TemplateMiddle,.TemplateTail]

private theorem keep {p : CodePoint} (bad : ParseFailure.Closed {} excluded p) :
    ¬trivia {} (p::src) rest := by
  rintro (hit|hit|hit|hit|hit)
  all_goals exact ParseFailure.Closed.noLexical bad (by decide) hit

private theorem readName (g : Goal) {ps : Source} (name : Name ps) (rest : Source) :
    lexical {} g.nt (ps ++ rest) rest := by
  have alt : ⟨[],[.call .CommonToken []],.always⟩ ∈ productions {} g.nt := by
    cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  unfold lexical
  rw [show input (ps ++ rest) = input ps ++ input rest by simp [input]]
  refine ⟨Derivation.call (part := input ps) (ts := input rest) alt (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input ps) (ts := input rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact name .done

private def returnName : Name ret.text :=
  longer (longer (longer (longer (longer (letter 114 rfl) 101 rfl)
    116 rfl) 117 rfl) 114 rfl) 110 rfl

private theorem keyword (g : Goal) (tail : Source) :
    Longest {} g (ret.text ++ 32::tail) ret.text (32::tail) := by
  let src := ret.text ++ 32::tail
  have bad : ParseFailure.Closed {} excluded 114 := rfl
  have nonnumeric (r : Source) : ¬lexical {} .NumericLiteral src r :=
    ParseFailure.Closed.noLexical bad (by decide)
  have recognized := readName g returnName (32::tail)
  let rows : LexicalRows {} g.nt src := LexicalTotal.rows {} (lexicalQuery {} g.nt src)
  have nonempty : rows.val ≠ [] := by
    obtain ⟨_,m,_⟩ := (rows.endpoint _).mp recognized
    exact List.ne_nil_of_mem m
  let best := LexicalRows.maximum (g := g) rows nonempty
  have max := best.maximal _ recognized
  have parts : ret.text ++ 32::tail = best.chunk ++ best.rest := best.parts
  have lengths := congrArg List.length parts
  simp only [List.length_append,List.length_cons] at max lengths
  have pos : 0 < ret.text.length := by decide
  have step : Longest {} g src best.chunk best.rest :=
    ⟨parts,List.ne_nil_of_length_pos (by omega),best.recognized,best.maximal,
      fun h => False.elim (nonnumeric _ h)⟩
  refine ⟨rfl,by decide,recognized,?_,fun h => False.elim (nonnumeric _ h)⟩
  intro other hit
  have bound := best.maximal _ hit
  by_cases larger : ret.text.length < best.chunk.length
  · have space : best.chunk[ret.text.length]? = some 32 := by
      rw [← List.getElem?_append_left (l₂ := best.rest) larger,← parts,
        List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    have lit := FormatControls.white_inside ((FormatControls.white_iff 32).mpr (by decide))
      step (keep bad) (List.mem_of_getElem? space)
    rcases lit with h|h|h|h
    all_goals exact False.elim (ParseFailure.Closed.noLexical bad (by decide) h)
  · simp only [List.length_cons]; omega

def gap (text : Source) : Source := 32::47::42::(text ++ [42,47])
def name (text : Source) (flag : Bool) : Token := ⟨[97],flag,gap text⟩
def ident (text : Source) := name text (containsLT text)
def source (text : Source) := ret.text ++ (gap text ++ [97])
def mask (text : Source) := false :: (emitMask (containsLT text) ++ [true])

private theorem scan (text : Source) (ok : Open text) :
    ∃ gs, Lexed {} .StatementList retArgs [] false [] gs
      (source text) [ret,ident text] (mask text) := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context {} .StatementList retArgs [] false
  obtain ⟨i,j,space⟩ := StableGoal.context {} .StatementList retArgs [ret] false
  obtain ⟨a,b,post⟩ := StableGoal.context {} .StatementList retArgs
    (whenInserted (containsLT text) [ret]) false
  let after := 47::42::(text ++ [42,47,97])
  refine ⟨[(r,t),(i,j),(i,j),(a,b)],?_⟩
  have spell : source text = ret.text ++ 32::after := by simp [source,gap,after]
  rw [spell]
  refine .emit (inserted := false) (marks := emitMask (containsLT text) ++ [true]) ctx
    (by intro; contradiction) (keyword _ after) (keep (p := 114) rfl) ?_
  refine (whitespace ((FormatControls.white_iff 32).mpr (by decide))
    (by intro; contradiction)).mpr ⟨space,?_⟩
  refine (multi_asi (rest := [97]) (by intro h; contradiction) ok).mpr ⟨space,?_⟩
  have flag : containsLT (gap text) = containsLT text := by
    change containsLT ([32,47,42] ++ (text ++ [42,47])) = _
    rw [TriviaAudit.append,TriviaAudit.append]
    exact Bool.or_false _
  have last (g : Goal) : Longest {} g [97] [97] [] :=
    ⟨rfl,by simp,readName g (letter 97 rfl) [],fun _ _ => Nat.zero_le _,
      fun h => False.elim (ParseFailure.Closed.noLexical (c := {}) (excluded := excluded)
        (p := 97) rfl (by decide) h)⟩
  rw [show ident text = ⟨[97],containsLT (gap text),gap text⟩ by rw [flag];rfl]
  refine .emit (inserted := containsLT text) (marks := [true]) post ?_ (last _) (keep (p := 97) rfl)
    (.eof (.inr rfl))
  intro _
  exact ⟨_,_,_,_,space,last _,keep (p := 97) rfl,.inl rfl⟩

private def expr (text : Source) (flag : Bool) : Part .AssignmentExpression [name text flag] := by
  intro env args rest out body next
  refine Derivation.call (part := [name text flag]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 18
    refine Derivation.call (part := [name text flag]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [name text flag]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [name text flag]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := [name text flag]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := name text flag) (letter 97 rfl (rest := []) .done) .done) rfl .done

def splitBody (text : Source) : Parse {} .StatementList retArgs [ret,semi,name text true,semi] := by
  refine Derivation.call (part := [ret,semi,name text true,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [ret,semi]) (ts := [name text true,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := [ret,semi]) (ts := [name text true,semi]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [ret,semi]) (ts := [name text true,semi])
      (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
      (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
      (by intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl) ?_ rfl .done
    exact Derivation.call (part := [ret,semi]) (ts := [name text true,semi]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl (.word rfl .done)) rfl .done
  · refine Derivation.call (part := [name text true,semi]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [name text true,semi]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
    refine Derivation.call (part := [name text true,semi]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl ?_) rfl .done
    exact Derivation.call (part := [name text true]) (ts := [semi]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (expr text true (rest := [semi]) .done) rfl (.word rfl .done)

def joinedBody (text : Source) :
    Parse {} .StatementList retArgs [ret,name text false,semi] := by
  iterate 2
    refine Derivation.call (part := [ret,name text false,semi]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [ret,name text false,semi]) (ts := [])
    (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl) ?_ rfl .done
  refine Derivation.call (part := [ret,name text false,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (.noLT rfl ?_)) rfl .done
  exact Derivation.call (part := [name text false]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (expr text false (rest := [semi]) .done) rfl (.word rfl .done)

theorem returnSite (text : Source) :
    restrictedToken {} .StatementList retArgs [ret] (name text true) [] := by
  refine ⟨.other,some .IdentifierName,?_⟩
  iterate 2 refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
      (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
      (by intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) trivial ?_
  refine .prior (part := [ret]) (suffix := []) ⟨.word rfl .done⟩ (.restricted ?_)
  iterate 20 refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp) ?_ ?_
  · exact ⟨⟨.token (letter 97 rfl .done) .done⟩,rfl⟩
  · exact .token ⟨letter 97 rfl .done⟩

open Checks.ASI (same_line)


theorem separated :
    RefinedText {} .StatementList retArgs (source [13,10])
      (restoreSpans [false,true,false,true] (root (splitBody [13,10]))) := by
  have ok : Open [13,10] := by
    intro left right bad
    rcases left with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> simp at bad
  obtain ⟨_,lex⟩ := scan [13,10] ok
  refine .parsed (marks := [false,true,false,true]) (tree := root (splitBody [13,10]))
    (original := [ret,name [13,10] true]) lex (splitBody [13,10]) ?_ ⟨.unchanged,rfl⟩
  refine .copy (same_line _ _ _ _ _ rfl) ?_
  refine .insert (role := .other) (.restricted (returnSite [13,10]) rfl) ?_
  refine .eof ?_ rfl
  rintro ⟨parse⟩
  have h := punctuation parse rfl rfl
  contradiction

theorem together :
    RefinedText {} .StatementList retArgs (source [32])
      (restoreSpans [false,false,true] (root (joinedBody [32]))) := by
  have ok : Open [32] := by
    intro left right bad
    rcases left with _|⟨_,_|⟨_,_⟩⟩ <;> simp at bad
  obtain ⟨_,lex⟩ := scan [32] ok
  refine .parsed (marks := [false,false,true]) (tree := root (joinedBody [32]))
    (original := [ret,name [32] false]) lex (joinedBody [32]) ?_ ⟨.unchanged,rfl⟩
  refine .copy (same_line _ _ _ _ _ rfl) (.copy (same_line _ _ _ _ _ rfl) ?_)
  refine .eof ?_ rfl
  rintro ⟨parse⟩
  have h := punctuation parse rfl rfl
  contradiction

end Checks.TriviaAudit
