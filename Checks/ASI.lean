import Ecma262.Grammar.ASI

namespace Checks.ASI
open Ecma262 Ecma262.Grammar Ecma262.Grammar.ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def debuggerToken : Token := ⟨[100,101,98,117,103,103,101,114],false,[]⟩
def cont : Token := ⟨[99,111,110,116,105,110,117,101],false,[]⟩
def nextYield : Token := ⟨[121,105,101,108,100],true,[10]⟩
def lp : Token := ⟨[40],false,[]⟩
def rp : Token := ⟨[41],false,[]⟩
def forTok : Token := ⟨[102,111,114],false,[]⟩
def doTok : Token := ⟨[100,111],false,[]⟩
def whileTok : Token := ⟨[119,104,105,108,101],false,[]⟩
def falsity : Token := ⟨[102,97,108,115,101],false,[]⟩

theorem same_line (c goal args before rest) {t : Token} (same : t.lineBefore = false) :
    ¬ mandatory c goal args before t rest := fun h => Bool.noConfusion (same.symm.trans h.1)

/-- Inverting a single grammar invocation retains its real parameter environment. -/
theorem topRule (p : Parse c goal args tokens) :
    ∃ r ∈ productions c goal,
      Derives c (bindArgs c (fun _ => false) args) r.rhs tokens [] := by
  cases p with
  | call rule _ sub _ next =>
    cases next
    exact ⟨_,rule,⟨sub⟩⟩

def debuggerStmt : Parse {} .DebuggerStatement [] [debuggerToken,semi] :=
  .call (part := [debuggerToken,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl .done)) rfl .done

theorem debugger_incomplete : ¬ Nonempty (Parse {} .DebuggerStatement [] [debuggerToken]) := by
  rintro ⟨p⟩
  obtain ⟨r,mem,⟨d⟩⟩ := topRule p
  change r ∈ rulesDebuggerStatement at mem
  simp only [rulesDebuggerStatement,List.mem_singleton] at mem
  subst r
  cases d with
  | word _ next => cases next

theorem debugger_insert :
    Steps {} .DebuggerStatement [] [] [debuggerToken] [debuggerToken,semi]
      [false,true] (roles .other debuggerStmt) :=
  .copy (same_line _ _ _ _ _ rfl) (.eof debugger_incomplete rfl)

theorem debugger_original :
    (restoreSpans [false,true] (root debuggerStmt)).span = [debuggerToken] := by
  exact restored_root debuggerStmt debugger_insert .unchanged

theorem no_extra_terminator (p : Parse c nt args ts) :
    ¬ Steps c nt args ts [] [semi] [true] [role] := by
  intro h
  cases h with
  | eof incomplete _ => exact incomplete ⟨p⟩

theorem restricted_continue (rest : Stream) :
    restrictedToken {} .ContinueStatement [] [cont] nextYield rest := by
  refine ⟨.other,none,?_⟩
  refine Reaches.call (r := ⟨[],[.word [99,111,110,116,105,110,117,101],.noLT,
    .call .LabelIdentifier [.pass .Yield,.pass .Await],.word [59]],.always⟩)
    (.tail _ (.head _)) (by simp) trivial ?_
  refine .prior (part := [cont]) (suffix := []) ⟨.word rfl .done⟩ (.restricted ?_)
  refine .call (r := ⟨[(.Yield,false)],[.word [121,105,101,108,100]],.always⟩)
    (.tail _ (.head _)) ?_ trivial (.word rfl)
  intro p b h
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem continue_cannot_skip (rest : Stream) :
    mandatory {} .ContinueStatement [] [cont] nextYield rest := by
  refine ⟨rfl,restricted_continue _,.other,?_,rfl⟩
  refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  exact .prior (part := [cont]) (suffix := []) ⟨.word rfl .done⟩ (.word rfl)

def header := [forTok,lp,semi,semi,rp,semi]

def forLoop : Parse {} .ForStatement [] header := by
  refine Derivation.call (part := header) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine .word rfl (.word rfl (.look rfl (.skip (.word rfl (.skip (.word rfl
    (.skip (.word rfl ?_))))))))
  refine Derivation.call (part := [semi]) (ts := [])
    (r := ⟨[],[.call .EmptyStatement []],.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact .call (part := [semi]) (ts := []) (r := ⟨[],_,.always⟩) (.head _)
    (by simp) (.word rfl .done) rfl .done

theorem protected_loop (steps : Steps {} .ForStatement [] [] original header marks
    (roles .other forLoop)) :
    marks[2]? ≠ some true ∧ marks[3]? ≠ some true ∧ marks[5]? ≠ some true :=
  ⟨fun h => (steps.protected h).2 rfl, fun h => (steps.protected h).2 rfl,
   fun h => (steps.protected h).1 rfl⟩

theorem lexical_header :
    childRole (childRole (childRole .other .ForStatement) .LexicalDeclaration) .UsingDeclaration =
      .forSeparator ∧
    childRole (childRole (childRole .other .ForStatement) .LexicalDeclaration) .AwaitUsingDeclaration =
      .forSeparator ∧
    childRole (childRole (childRole .other .ForStatement) .LexicalDeclaration) .BindingList =
      .other := ⟨rfl,rfl,rfl⟩

def doSource := [doTok,semi,whileTok,lp,falsity,rp]
def doLoop : Parse {} .DoWhileStatement [] (doSource ++ [semi]) := by
  refine Derivation.call (part := doSource ++ [semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := [semi]) (ts := [whileTok,lp,falsity,rp,semi])
    (r := ⟨[],[.call .EmptyStatement []],.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl (.word rfl (.word rfl ?_))
  · exact .call (part := [semi]) (ts := [whileTok,lp,falsity,rp,semi])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word rfl .done) rfl .done
  refine Derivation.call (part := [falsity]) (ts := [rp,semi])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl (.word rfl .done))
  iterate 19 refine Derivation.call (part := [falsity]) (ts := [rp,semi]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [falsity]) (ts := [rp,semi])
    (r := ⟨[],[.call .Literal []],.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [falsity]) (ts := [rp,semi])
    (r := ⟨[],[.token .BooleanLiteral []],.always⟩)
    (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl .done
  exact .call (part := input falsity.text) (ts := []) (r := ⟨[],[.chars [102,97,108,115,101]],.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := falsity.text) (ts := []) rfl .done) rfl .done

theorem same_line_do :
    (roles .other doLoop)[6]? = some .doWhileEnd ∧
    insertSemicolon .doWhileEnd (.offending false false (afterRightParen doSource)) = true ∧
    insertSemicolon .other (.offending false false (afterRightParen doSource)) = false :=
  ⟨rfl,rfl,rfl⟩

/- A complete source-level witness for a Script consisting of the
single token debugger. All three lexical obligations and the negative
pre-insertion syntax premise are established from the grammar. -/
namespace SourceCheck

def excluded : List NT := [
  .WhiteSpace,.LineTerminator,.Comment,.MultiLineComment,.SingleLineComment,.HashbangComment,
  .HTMLCloseComment,.NumericLiteral,.DecimalLiteral,.DecimalIntegerLiteral,.DecimalDigit,
  .DecimalBigIntegerLiteral,.NonZeroDigit,.NonDecimalIntegerLiteral,.BinaryIntegerLiteral,
  .OctalIntegerLiteral,.HexIntegerLiteral,.LegacyOctalIntegerLiteral,.NonOctalDecimalIntegerLiteral]

def excludesD : List Atom → Bool
  | .call nt _ :: _ => excluded.contains nt
  | .chars (p :: _) :: _ => p != 100
  | .char k :: _ => !k.accepts 100
  | _ => false

theorem closed : excluded.all (fun nt =>
    (productions {} nt).all fun r => excludesD r.rhs) = true := by decide +kernel

theorem notD (d : Derivation {} (productions {}) ρ body ts rest)
    (h : excludesD body) (source : ts = input (100 :: tail)) : False := by
  induction d with
  | done | word | token | noLT | look | take | skip => contradiction
  | @chars text ρ body ts rest ps eq next ih =>
    cases ps with
    | nil => simp [← eq] at h; contradiction
    | cons p ps =>
      simp only [input,List.map_cons,List.cons_append,List.cons.injEq,Token.mk.injEq] at source
      have hp : p = 100 := by simpa using source.1
      subst p
      simp [← eq,excludesD] at h
      exact h rfl
  | char accepted _ _ =>
    simp only [input,List.map_cons,List.cons.injEq,Token.mk.injEq] at source
    simp [excludesD,← show _ = (100 : CodePoint) by simpa using source.1,accepted] at h
  | call rule _ _ _ _ ih _ =>
    have all := List.all_eq_true.mp closed _ (List.contains_iff_mem.mp h)
    exact ih (List.all_eq_true.mp all _ rule) source

theorem noLexical (bad : nt ∈ excluded) :
    ¬lexical {} nt debuggerToken.text [] := by
  rintro ⟨d⟩
  exact notD d (List.contains_iff_mem.mpr bad) (tail := [101,98,117,103,103,101,114]) rfl

theorem notTrivia : ¬trivia {} debuggerToken.text [] := by
  intro tr
  rcases tr with a|a|a|a|a <;> exact noLexical (by decide) a

abbrev Name (letters : Source) :=
  ∀ {ρ rest out body}, Derivation {} (productions {}) ρ body rest out →
    Derivation {} (productions {}) ρ (.call .IdentifierName [] :: body) (input letters ++ rest) out

def letter (p : CodePoint) (ok : Class.accepts .idStart p) : Name [p] := by
  intro ρ rest out body next
  refine Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 3 refine Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .char ok .done

def longer {ps : Source} (name : Name ps) (p : CodePoint)
    (ok : Class.accepts .idContinue p) : Name (ps ++ [p]) := by
  intro ρ rest out body next
  refine Derivation.call (part := input (ps ++ [p])) (ts := rest)
    (r := ⟨[],[.call .IdentifierName [],.call .IdentifierPart []],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  simp only [input,List.map_append,List.append_assoc]
  refine name (rest := input [p] ++ rest) ?_
  iterate 3 refine Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .char ok .done

def debuggerName : Name debuggerToken.text :=
  longer (longer (longer (longer (longer (longer (longer (letter 100 rfl)
    101 rfl) 98 rfl) 117 rfl) 103 rfl) 103 rfl) 101 rfl) 114 rfl

theorem recognized : lexical {} .InputElementHashbangOrRegExp debuggerToken.text [] := by
  refine ⟨Derivation.call (part := input debuggerToken.text) (ts := [])
    (r := ⟨[],[.call .CommonToken []],.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input debuggerToken.text) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact debuggerName .done

theorem whole : Longest {} .initial debuggerToken.text debuggerToken.text [] :=
  ⟨rfl,by decide,recognized,fun _ _ => Nat.zero_le _,
   fun num => False.elim (noLexical (by decide) num)⟩


/-- The production closure is checked against the generated table, so
omitting one transitively reachable ending invalidates this certificate. -/
def finalGoals : List NT := [
  .ScriptBody, .StatementList, .StatementListItem, .Declaration, .LexicalDeclaration,
  .AwaitUsingDeclaration, .UsingDeclaration, .ClassDeclaration, .ClassTail, .HoistableDeclaration,
  .AsyncGeneratorDeclaration, .AsyncFunctionDeclaration, .GeneratorDeclaration, .FunctionDeclaration,
  .Statement, .DebuggerStatement, .TryStatement, .Finally, .Block, .Catch, .ThrowStatement,
  .LabelledStatement, .LabelledItem, .WithStatement, .ReturnStatement, .BreakStatement,
  .ContinueStatement, .BreakableStatement, .SwitchStatement, .CaseBlock, .IterationStatement,
  .ForInOfStatement, .ForStatement, .WhileStatement, .DoWhileStatement, .IfStatement,
  .ExpressionStatement, .EmptyStatement, .VariableStatement, .BlockStatement]

def finalAtom : Atom → Bool
  | .call nt _ => finalGoals.contains nt
  | .word w => w == [59] || w == [125]
  | _ => false

def trailing : List Atom → Bool
  | [] | [.look ..] => true
  | _ => false

theorem empty_tail (d : Derivation c g ρ body ts rest) (h : trailing body) :
    ts = rest := by
  cases d <;> try contradiction
  · rfl
  · rename_i next
    cases next <;> first | rfl | contradiction

def ends : List Atom → Bool
  | [] => false
  | a :: tail => (trailing tail && finalAtom a) || ends tail

theorem endings : finalGoals.all (fun nt =>
    (productions {} nt).all fun r => ends r.rhs) = true := by decide +kernel

theorem ends_cons {a : Atom} {body : List Atom} :
    ends (a :: body) = true ↔ (trailing body = true ∧ finalAtom a = true) ∨ ends body = true := by
  simp [ends]

def punctuated (ts : Stream) := ts.getLast?.any (fun t => finalAtom (.word (t.text.map Fin.val)))

theorem append_preserves (pre : Stream) (h : punctuated ts) : punctuated (pre ++ ts) := by
  cases ts with
  | nil => contradiction
  | cons t tail => unfold punctuated at *
                   rw [List.getLast?_append]
                   cases he : (t::tail).getLast? with
                   | none => rw [he] at h; contradiction
                   | some t => rw [he] at h; exact h

theorem punctuation (d : Derivation {} (productions {}) ρ body ts rest)
    (last : ends body) (eof : rest = []) : punctuated ts := by
  induction d with
  | done => contradiction
  | chars _ _ ih =>
    have h := (ends_cons.mp last).resolve_left (by simp [finalAtom])
    exact append_preserves _ (ih h eof)
  | char _ _ ih | token _ _ _ ih =>
    have h := (ends_cons.mp last).resolve_left (by simp [finalAtom])
    exact append_preserves [_] (ih h eof)
  | word eq next ih =>
    rcases ends_cons.mp last with ⟨z,h⟩|h
    · have fixed := (empty_tail next z).trans eof
      subst_vars
      exact h
    · exact append_preserves [_] (ih h eof)
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact ih ((ends_cons.mp last).resolve_left (by simp [finalAtom])) eof
  | take _ ih =>
    exact ih (ends_cons.mpr (.inr ((ends_cons.mp last).resolve_left (by simp [finalAtom])))) eof
  | call rule _ _ _ next ih cont =>
    rcases ends_cons.mp last with ⟨z,h⟩|h
    · have fixed := empty_tail next z
      have hnt := List.all_eq_true.mp endings _ (List.contains_iff_mem.mp h)
      exact ih (List.all_eq_true.mp hnt _ rule) (fixed.trans eof)
    · exact append_preserves _ (cont h eof)

theorem missing : ¬Nonempty (Parse {} .Script [] [debuggerToken]) := by
  rintro ⟨p⟩
  obtain ⟨r,mem,⟨d⟩⟩ := topRule p
  change r ∈ rulesScript at mem
  simp only [rulesScript,List.mem_singleton] at mem
  subst r
  cases d with
  | skip next => cases next
  | take next =>
    have := punctuation next rfl rfl
    contradiction

def script : Parse {} .Script [] [debuggerToken,semi] := by
  refine Derivation.call (part := [debuggerToken,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 3 refine Derivation.call (part := [debuggerToken,semi]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [debuggerToken,semi]) (ts := [])
    (r := ⟨[],[.call .DebuggerStatement []],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  exact .call (part := [debuggerToken,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl .done)) rfl .done

theorem source_to_script :
    Text {} .Script [] debuggerToken.text (restoreSpans [false,true] (root script)) := by
  refine .parsed (gs := [(false,false)]) (original := [debuggerToken]) ?_ script
    (.copy (same_line _ _ _ _ _ rfl) (.eof missing rfl)) .unchanged
  exact .emit (inserted := false) (marks := [true]) (.inl rfl) (by simp) whole notTrivia (.eof (.inr rfl))

theorem preserved : sourceText (restoreSpans [false,true] (root script)).span = debuggerToken.text := rfl

end SourceCheck

theorem first_call (hit : atToken c goal args before t rest role gap kind) :
    ∃ r ∈ productions c goal, Reaches c t rest (bindArgs c (fun _ => false) args)
      (childRole .other goal) r.rhs before role gap kind := by
  cases hit with
  | call rule _ _ sub => exact ⟨_,rule,sub⟩
  | prior _ next => cases next

theorem single_word (d : Derivation c g ρ [.word text] ts rest) :
    ts.length = rest.length + 1 := by
  cases d with
  | word _ next => cases next; rfl

theorem past_word (hit : Reaches c t rest ρ parent (.word w :: body) (h :: before) role gap kind) :
    Reaches c t rest ρ parent body before role gap kind := by
  generalize eq : h :: before = consumed at hit
  cases hit with
  | word => contradiction
  | @prior _ _ part suffix _ _ _ _ _ past next =>
    obtain ⟨d⟩ := past
    have len := single_word d
    simp at len
    cases part with
    | nil => simp at len
    | cons hd tail =>
      simp at len
      have ht : tail = [] := List.length_eq_zero_iff.mp (by omega)
      subst tail
      simp at eq
      rw [eq.2]
      exact next

theorem debugger_offends (t : Token) (rest : Stream) (notSemi : t.text.map Fin.val ≠ [59]) :
    ¬allowed {} .DebuggerStatement [] [debuggerToken] t rest := by
  rintro ⟨role,gap,kind,hit⟩
  obtain ⟨r,mem,d⟩ := first_call hit
  change r ∈ rulesDebuggerStatement at mem
  simp only [rulesDebuggerStatement,List.mem_singleton] at mem
  subst r
  have last := past_word d
  generalize eq : ([] : Stream) = consumed at last
  cases last with
  | word w => exact notSemi w
  | prior _ next => cases next

theorem right_brace (rest : Stream) :
    BeforeToken {} .DebuggerStatement [] [debuggerToken] ⟨[125],false,[]⟩ rest .other :=
  .offending (debugger_offends _ _ (by decide)) rfl (by intro impossible; contradiction)

theorem newline (rest : Stream) :
    BeforeToken {} .DebuggerStatement [] [debuggerToken] nextYield rest .other :=
  .offending (debugger_offends _ _ (by decide)) rfl (by intro impossible; contradiction)

def slash : Token := ⟨[47],true,[10]⟩

/-- An actual division remains possible across a newline, even with a
suffix that cannot finish the expression. Testing only complete parses
of that suffix would permit spurious insertions. -/
theorem division (rest : Stream) :
    allowed {} .MultiplicativeExpression [] [falsity] slash rest := by
  refine ⟨.other,false,none,?_⟩
  refine Reaches.call (r := ⟨[],[.call .MultiplicativeExpression [.pass .Yield,.pass .Await],
    .call .MultiplicativeOperator [],.call .ExponentiationExpression [.pass .Yield,.pass .Await]],
    .always⟩) (.tail _ (.head _)) (by simp) trivial ?_
  refine .prior (part := [falsity]) (suffix := []) ⟨?_⟩ ?_
  · iterate 7 refine Derivation.call (part := [falsity]) (ts := slash :: rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [falsity]) (ts := slash :: rest)
      (r := ⟨[],[.call .Literal []],.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    refine Derivation.call (part := [falsity]) (ts := slash :: rest)
      (r := ⟨[],[.token .BooleanLiteral []],.always⟩)
      (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl .done
    exact .call (part := input falsity.text) (ts := []) (r := ⟨[],[.chars [102,97,108,115,101]],.always⟩)
      (.tail _ (.head _)) (by simp) (.chars (ps := falsity.text) (ts := []) rfl .done) rfl .done
  · exact .call (r := ⟨[],[.word [47]],.always⟩) (.tail _ (.head _)) (by simp) trivial (.word rfl)

theorem cannot_reinterpret_division
    (ctx : lexicalContext {} .MultiplicativeExpression [] [falsity] false false false)
    (scanned : Longest {} .div source [47] rest)
    (probe : lookaheadAtInsertion {} .MultiplicativeExpression [] [falsity] false [10] source chunk) :
    [47] = chunk :=
  lookaheadAtInsertion.fixed (pending := [10]) (suffix := []) ctx scanned (division []) probe

end Checks.ASI
