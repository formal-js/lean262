import Ecma262.Grammar.HTMLComments
import Ecma262.Grammar.BlockText.Marks
import Ecma262.Grammar.Chart.StableGoal
import Ecma262.Grammar.Chart.LexicalTotal
import Checks.ParseFailure

namespace Checks.HTMLComments
open Ecma262 Grammar Grammar.ASI Chart
open Grammar.TriviaAudit Grammar.HTMLComments

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
def web : Config := {annexB := true}
def modCfg : Config := {annexB := true,moduleGoal := true}
theorem enabled : Web web := rfl

theorem fullOpen (before : Stream) (first : Bool) :
    ∃ gs, Lexed web .Script [] before first [] gs [60,33,45,45,120] [] [] := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context web .Script [] before first
  exact ⟨[(r,t)], (open_asi (chunk := [120]) (rest := []) enabled rfl trivial).mpr
    ⟨ctx,.eof (.inl rfl)⟩⟩

theorem plainOpen (rest : Source) :
    ¬lexical modCfg .Comment [60,33,45,45,120] rest := by
  have blocked : ParseFailure.Closed modCfg [.Comment,.MultiLineComment,.SingleLineComment] 60 := rfl
  exact ParseFailure.Closed.noLexical blocked (.head _)

theorem emptyOpen : Open [] := by intro left right h; cases left <;> contradiction

def pad : Source := [32,47,42,42,47,9]

theorem padding : Padding pad := by
  refine ⟨[32],[47,42,42,47,9],rfl,?_,.more (text:=[]) (white:=[9]) (later:=[])
    rfl emptyOpen ?_ .nil⟩
  all_goals simp; exact (FormatControls.white_iff _).mpr (by decide)

def payload : Source := pad ++ [45,45,62,120]

theorem close (rest : Source) : lexical web .HTMLCloseComment (payload ++ rest) rest :=
  (closing enabled).mpr ⟨pad,[120],rfl,padding,rfl⟩

theorem noModuleClose (rest : Source) : ¬lexical modCfg .HTMLCloseComment (payload ++ rest) rest :=
  module_disabled rfl (by decide)

theorem initialIgnored : ∃ gs, Lexed web .Script [] [] true [] gs payload [] [] := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context web .Script [] [] true
  exact ⟨[(r,t)],(initial_asi (chunk := payload) (rest := []) enabled (close []) trivial).mpr
    ⟨ctx,.eof (.inl rfl)⟩⟩

theorem late : Longest web .div [45,45,62,120] [45,45] [62,120] ∧
    ¬ trivia web [45,45,62,120] [62,120] := decrement (by decide) web _

def part : Source := 13::10::payload

theorem afterCRLF (tail : Source) :
    lexical web .SingleLineHTMLCloseComment (part ++ tail) tail :=
  (line_close enabled).mpr ⟨payload ++ tail, TriviaAudit.sequence.mpr (.inr rfl), close tail⟩

theorem one (g : Goal) : Longest web g (part ++ [10,59]) part [10,59] :=
  line_longest enabled _ (afterCRLF _) (show Line 10 by decide)

theorem breaks :
    containsLT part = true ∧ containsLT payload = false :=
  ⟨as_line enabled (rest := []) (afterCRLF []),closing_clean enabled (rest := []) (close [])⟩

theorem fused (g : Goal) :
    Longest web g ([47,42,10,42,47] ++ payload) ([47,42,10,42,47] ++ payload) [] ∧
    ¬Longest web g ([47,42,10,42,47] ++ payload) [47,42,10,42,47] payload := by
  have hit : lexical web .MultiLineComment ([47,42,10,42,47] ++ payload) [] :=
    (web_multi enabled).mpr ⟨[],10,[],payload,rfl,emptyOpen,rfl,by decide,emptyOpen,.inr (close [])⟩
  have whole := block_longest (chunk := [47,42,10,42,47] ++ payload) (rest := []) enabled g trivial hit
  exact ⟨whole,fun alt => by have bad := (whole.unique alt).2; contradiction⟩

theorem newline (g : Goal) : Longest web g [10,59] [10] [59] := by
  apply (plain_line enabled g (by decide)).mpr
  intro tail other
  obtain ⟨mid,seq,cl⟩ := (line_close enabled).mp other
  obtain ⟨pre,text,e,_⟩ := (closing enabled).mp cl
  rcases TriviaAudit.sequence.mp seq with ⟨q,eq,_⟩|eq
  all_goals
    have len := congrArg List.length eq
    simp [e] at len <;> omega

def token : Token := ⟨[59],true,part ++ [10]⟩

theorem followed : ∃ gs, Lexed web .Script [] [] true [] ((false,false)::gs)
    (part ++ [10,59]) [token] [false] := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context web .Script [] [] false
  have sem := BlockText.longest (p:=59) web [] false r (.inl rfl) (by intro; contradiction)
  have step := StableGoal.longest (first:=false) (r:=r) (t:=false) rfl sem r t
  refine ⟨[(r,t),(r,t)],(line_asi (chunk:=part) (rest:=[10,59]) enabled (afterCRLF _)
    (show Line 10 by decide)).mpr ⟨.inl rfl,?_⟩⟩
  exact .discard ctx (newline _) (.inr (.inl (line.mpr ⟨10,rfl,by decide⟩)))
    (.emit (inserted:=false) ctx (by intro; contradiction) step
      (BlockText.notTrivia (.inl rfl)) (.eof (.inl rfl)))

theorem lineFlag : token.lineBefore = true ∧ ∃ later, token.leading = part ++ later := by
  obtain ⟨_,scan⟩ := followed
  exact Grammar.HTMLComments.line_before (chunk:=part) (rest:=[10,59]) enabled (afterCRLF _)
    (show Line 10 by decide) scan

theorem noModuleSkip (gs : List (Bool × Bool)) :
    ¬Lexed modCfg .Module [] [] true [] gs [60,33,45,45,120] [] [] := by
  have blocked : ParseFailure.Closed modCfg
      [.WhiteSpace,.LineTerminator,.Comment,.MultiLineComment,.SingleLineComment,.HashbangComment,
       .HTMLCloseComment] 60 := rfl
  intro h
  cases h.scan with
  | discard _ skip _ =>
    rcases skip with hit|hit|hit|hit|hit
    all_goals exact ParseFailure.Closed.noLexical blocked (by decide) hit

def empty : Parse web .Script [] [] :=
  .call (part := []) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) (.skip .done) rfl .done

def result := restoreSpans [] (root empty)

theorem script {src : Source} (lexed : ∃ gs, Lexed web .Script [] [] true [] gs src [] []) :
    RefinedText web .Script [] src result := by
  obtain ⟨_,scan⟩ := lexed
  exact .parsed scan empty .finish ⟨.unchanged,rfl⟩

theorem ignored :
    RefinedText web .Script [] [60,33,45,45,120] result ∧
    RefinedText web .Script [] payload result ∧
    RefinedText web .Script [] part result := by
  refine ⟨script (fullOpen [] true),script initialIgnored,script ?_⟩
  exact ⟨[(false,false)],(line_asi (chunk := part) (rest := []) enabled (afterCRLF []) trivial).mpr
    ⟨.inl rfl,.eof (.inl rfl)⟩⟩

open Grammar.ParseFailure
set_option maxHeartbeats 5000000

namespace Modules

/- Reuse the proposed FIRST sets from Checks.ParseFailure. The kernel
checks them again for this configuration and each operator spelling.
Any production that begins with two minus signs must rule out a greater-than
sign immediately afterward. If a module derivation starts with a semicolon,
its role must be EmptyStatement, which excludes insertion by ASI. -/
def roots := [NT.ModuleBody,.ModuleItemList,.ModuleItem,.ImportDeclaration,.ExportDeclaration] ++
  Checks.ParseFailure.closeParen
def starts := roots.filter LexicalAudit.syntactic
def tokens := roots.filter (fun n => !LexicalAudit.syntactic n)

def guard (empty : Bool) : List Atom → Bool
  | .call n _ :: _ => starts.contains n
  | .token n _ :: _ => tokens.contains n
  | .word w :: rest => (w != [45,45] || excludesFirst roots 62 rest) &&
      (w != [59] || empty)
  | .look .. :: rest => guard empty rest
  | _ => false

def valid (nt : NT) (r : Rule) := guard (nt == .EmptyStatement) r.rhs

theorem checked : starts.all (fun n => (productions modCfg n).all (valid n)) = true := by decide +kernel

theorem less : Closed modCfg roots 60 := by decide +kernel
theorem greater : Closed modCfg roots 62 := by decide +kernel
theorem noSemi : Closed modCfg tokens 59 := by decide +kernel
theorem noMinus : Closed modCfg tokens 45 := by decide +kernel

variable {env : Env} {body : List Atom} {ts rest tail : Stream} {parent : SemicolonRole}
  {t : Token} {u : Token} {suffix : Source} {empty : Bool}

def Front (t : Token) (tail : Stream) :=
  t.text = [59] ∨ t.text = [45,45] ∧ ∃ u us more, tail = u::us ∧ u.text = 62::more

theorem front (d : Derivation modCfg (productions modCfg) env body ts rest)
    (ok : guard empty body) (flag : empty = true → parent = .emptyStatement)
    (eq : ts = t::tail) (hit : Front t tail) :
    t.text = [59] ∧ (roles parent d).head? = some .emptyStatement := by
  induction d generalizing parent empty with
  | @word _ _ _ _ _ _ spell next ih =>
    cases eq
    rw [← spell] at ok
    rcases hit with h|⟨h,u,us,more,e,s⟩
    · simp only [h,guard] at ok
      have emptyRole : parent = .emptyStatement := flag (Bool.and_eq_true_iff.mp ok).2
      exact ⟨h,by rw [emptyRole];rfl⟩
    · rw [h] at ok
      exact False.elim (Closed.noStart greater next (Bool.and_eq_true_iff.mp ok).1 e s)
  | @token _ _ _ _ _ _ _ lex next inner ih =>
    cases eq
    rcases hit with h|⟨h,_⟩
    · rw [h] at lex
      exact False.elim (Closed.noStart noSemi lex ok (t:=⟨[59],false,[]⟩) (tail:=[]) rfl rfl)
    · rw [h] at lex
      exact False.elim (Closed.noStart noMinus lex ok (t:=⟨[45],false,[]⟩) (tail:=input [45]) rfl rfl)
  | look _ _ ih => exact ih ok flag eq
  | @call n r _ _ _ _ _ _ member _ _ _ _ inner ih =>
    have all := List.all_eq_true.mp checked n (List.contains_iff_mem.mp ok)
    have child : (n == .EmptyStatement) = true → childRole parent n = .emptyStatement := by
      intro e; rw [beq_iff_eq.mp e];rfl
    obtain ⟨h,k⟩ := inner (List.all_eq_true.mp all r member) child eq
    exact ⟨h,by rw [roles,List.head?_append,k];rfl⟩
  | done | chars | char | noLT | take | skip => contradiction

theorem module_front (d : Parse modCfg .Module [] (t :: tail)) (hit : Front t tail) :
    t.text = [59] ∧ (roles .other d).head? = some .emptyStatement := by
  generalize e : t::tail = xs at d
  cases d with
  | call mem _ sub _ next =>
    cases next
    rw [List.append_nil] at e
    subst_vars
    change _ ∈ rulesModule at mem
    simp only [rulesModule,List.mem_singleton] at mem
    subst_vars
    cases sub with
    | skip after => cases after
    | take body =>
      obtain ⟨h,k⟩ := front (parent := .other) (empty := false) body rfl (by simp) (List.append_nil _) hit
      exact ⟨h,by change (roles .other body ++ []).head? = _; rw [List.append_nil,k]⟩

theorem no_less (d : Parse modCfg .Module [] (t :: tail)) (h : t.text = 60::suffix) : False := by
  obtain ⟨r,mem,⟨body⟩⟩ := Checks.ASI.topRule d
  change _ ∈ rulesModule at mem
  simp only [rulesModule,List.mem_singleton] at mem
  subst r
  cases body with
  | skip after => cases after
  | take body => exact Closed.noStart less body rfl rfl h

inductive Bad : Stream → Prop where
  | less {t : Token} {suffix : Source} {ts : Stream} (h : t.text = 60::suffix) : Bad (t :: ts)
  | close {t u : Token} {suffix : Source} {ts : Stream}
      (h : t.text = [45,45]) (next : u.text = 62::suffix) (line : u.lineBefore = false) :
      Bad (t :: u :: ts)

theorem no_steps (d : Parse modCfg .Module [] tail)
    (s : Steps modCfg .Module [] [] ts tail ms (roles .other d)) (bad : Bad ts) : False := by
  generalize er : roles .other d = rs at s
  cases s with
  | finish | eof => cases bad
  | insert site _ =>
    have first := (module_front d (.inl rfl)).2
    rw [er] at first
    exact site.permitted.1 (Option.some.inj first)
  | copy _ more =>
    cases bad with
    | less h => exact no_less d h
    | close h next line =>
      cases more with
      | insert site _ =>
        cases site with
        | offending _ f =>
          simp [insertSemicolon,afterRightParen,line,next,h] at f
        | restricted _ f => simp [insertSemicolon,line] at f
      | copy =>
        have wrong := (module_front d (.inr ⟨h,_,_,_,rfl,next⟩)).1
        rw [h] at wrong
        contradiction

def Rejects (src : Source) :=
  ∀ ⦃first pending gs ts⦄, Scan modCfg first pending gs src ts → Bad ts

theorem Rejects.failure {src : Source} (bad : Rejects src) : ParseFailure modCfg .Module [] src := by
  apply ParseFailure.iff_no_tree.mpr
  rintro ⟨_,⟨⟨lex,d,s,_⟩⟩⟩
  exact no_steps d s (bad lex.scan)

theorem Rejects.rejected {src : Source} (bad : Rejects src) (tree : Node) :
    ¬RefinedText modCfg .Module [] src tree :=
  fun h => TextDerivation.excludes_failure (.asi h.text) bad.failure

theorem operator {p : CodePoint} (src : Source) (mark : p = 60 ∨ p = 62)
    (scan : Scan modCfg first pending gs (p::src) ts) :
    ∃ text tail, ts = ⟨p::text,containsLT pending,pending⟩ :: tail := by
  cases scan with
  | discard _ skip _ =>
    have closed : Closed modCfg [.WhiteSpace,.LineTerminator,.Comment,.MultiLineComment,
        .SingleLineComment,.HashbangComment,.HTMLCloseComment] p := by
      rcases mark with rfl|rfl <;> rfl
    rcases skip with hit|hit|hit|hit|hit
    all_goals exact False.elim (Closed.noLexical closed (by decide) hit)
  | @emit _ _ _ _ chunk _ _ _ _ step _ _ =>
    cases chunk with
    | nil => exact False.elim (step.nonempty rfl)
    | cons q text =>
      have e := (List.cons.inj step.parts).1
      exact ⟨_,_,by rw [e]⟩

theorem openingRejected (src : Source) : Rejects (60::src) := by
  intro first pending gs ts scan
  obtain ⟨text,tail,rfl⟩ := operator src (.inl rfl) scan
  exact .less rfl

theorem closingRejected (src : Source) : Rejects (45::45::62::src) := by
  intro first pending gs ts scan
  have late (g : Goal) : g = .initial → ¬Web modCfg := by intro _ h; contradiction
  cases scan with
  | discard step skip _ =>
    obtain ⟨rfl,rfl⟩ := step.unique (decrement_of (late _) src).1
    exact False.elim ((decrement_of (late .initial) src).2 skip)
  | emit step _ more =>
    obtain ⟨rfl,rfl⟩ := step.unique (decrement_of (late _) src).1
    obtain ⟨text,tail,rfl⟩ := operator src (.inr rfl) more
    exact .close rfl rfl rfl

theorem Rejects.discard {src chunk rest : Source} (later : Rejects rest)
    (hit : ∀ g, Longest modCfg g src chunk rest)
    (skip : trivia modCfg src rest) : Rejects src := by
  intro first pending gs ts scan
  cases scan with
  | endOfInput =>
    have len := ParseFailure.shorter (hit .initial)
    contradiction
  | discard step _ more =>
    obtain ⟨rfl,rfl⟩ := step.unique (hit _)
    exact later more
  | emit step keep _ =>
    obtain ⟨rfl,rfl⟩ := step.unique (hit _)
    exact False.elim (keep skip)

theorem Rejects.blank {p : CodePoint} {src : Source} (later : Rejects src)
    (w : FormatControls.White p) : Rejects (p :: src) :=
  later.discard (chunk := [p]) (fun g => FormatControls.white_longest modCfg g w _ (fun _ => rfl))
    (.inl ((FormatControls.white_lexical modCfg p src src).mpr ⟨w,rfl⟩))

theorem Rejects.breakLine {p : CodePoint} {src : Source} (later : Rejects src)
    (h : Line p) : Rejects (p :: src) := by
  intro first pending gs ts scan
  cases scan with
  | emit step keep _ => exact False.elim (keep (line_trivia h step.recognized))
  | discard step skip more =>
    have closed : Closed modCfg [.WhiteSpace,.Comment,.MultiLineComment,
        .SingleLineComment,.HashbangComment,.HTMLCloseComment] p := by
      simp only [Line,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> rfl
    rcases skip with hit|hit|hit|hit|hit
    all_goals try exact False.elim (Closed.noLexical closed (by decide) hit)
    obtain ⟨_,e,_⟩ := line.mp hit
    obtain ⟨_,rfl⟩ := List.cons.inj e
    exact later more

theorem Rejects.delimited {text src : Source} (later : Rejects src) (clean : Open text) :
    Rejects (47::42::(text ++ 42::47::src)) := by
  have ordinary : ¬Web modCfg := by intro h;contradiction
  have grammar : productions modCfg .Comment = rulesComment := rfl
  unfold rulesComment at grammar
  exact later.discard (chunk := 47::42::(text ++ [42,47])) (fun _ => multi_longest ordinary clean)
    (.inr (.inr (.inl ((alternatives grammar).mpr (.inl
      ((multi ordinary).mpr ⟨_,rfl,clean⟩))))))

theorem Rejects.whites {text src : Source} (later : Rejects src)
    (ws : ∀ p ∈ text, FormatControls.White p) : Rejects (text ++ src) := by
  induction text with
  | nil => exact later
  | cons p ps ih =>
    exact (ih (fun q m => ws q (.tail _ m))).blank (ws p (.head _))

theorem Rejects.blocks {text src : Source} (later : Rejects src) (bs : Blocks text) :
    Rejects (text ++ src) := by
  induction bs with
  | nil => exact later
  | more _ clean ws _ ih =>
    simp only [List.cons_append,List.append_assoc]
    exact (ih.whites ws).delimited clean

theorem padded {pre : Source} (good : Padding pre) (src : Source) :
    Rejects (pre ++ 45::45::62::src) := by
  obtain ⟨_,_,rfl,w,b⟩ := good
  rw [List.append_assoc]
  exact ((closingRejected src).blocks b).whites w

theorem examples (tree : Node) :
    ¬RefinedText modCfg .Module [] [60,33,45,45,120] tree ∧
    ¬RefinedText modCfg .Module [] payload tree ∧
    ¬RefinedText modCfg .Module [] part tree :=
  ⟨(openingRejected _).rejected tree,(padded padding [120]).rejected tree,
    (((padded padding [120]).breakLine (p:=10) (by decide)).breakLine (p:=13) (by decide)).rejected tree⟩

end Modules

namespace Operators

/- In `a --> b ;<!--x`, the two minus signs after `a` are a postfix
decrement operator and the greater-than sign is a relational operator.
The opening marker after the statement starts a comment. -/

def a : Token := ⟨[97],false,[]⟩
def dec : Token := ⟨[45,45],false,[32]⟩
def gt : Token := ⟨[62],false,[]⟩
def b : Token := ⟨[98],false,[32]⟩
def term : Token := ⟨[59],false,[32]⟩
def tokens : Stream := [a,dec,gt,b,term]
def source : Source := [97,32,45,45,62,32,98,32,59,60,33,45,45,120]

variable {p : CodePoint} {t : Token} {rest : Stream} {env : Env}
def letter (p : CodePoint) (ok : Class.accepts .idStart p) (suffix : Stream) (env : Env) :
    Derivation web (productions web) env [.call .IdentifierName []] (input [p] ++ suffix) suffix := by
  iterate 4
    refine Derivation.call (part := input [p]) (ts := suffix)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .char ok .done

def lhs (t : Token) (eq : t.text = [p]) (ok : Class.accepts .idStart p)
    (word : (Condition.exclude ReservedWord).holds web (spelling [t]) = true)
    {args : List Argument} {body : List Atom} {tail : Stream}
    (next : Derivation web (productions web) env body rest tail) :
    Derivation web (productions web) env (.call .LeftHandSideExpression args::body)
      (t :: rest) tail := by
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2
    refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) ?_ word .done
  exact .token (by rw [eq];exact letter _ ok [] _) .done

def compare {args : List Argument} :
    Derivation web (productions web) env [.call .RelationalExpression args]
      (a::dec::gt::b::rest) rest := by
  refine Derivation.call (part := [a,dec,gt,b]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [a,dec]) (ts := gt::b::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · iterate 5
      refine Derivation.call (part := [a,dec]) (ts := gt::b::rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [a,dec]) (ts := gt::b::rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    exact lhs (p:=97) a rfl rfl rfl (.noLT rfl (.word rfl .done))
  · iterate 6
      refine Derivation.call (part := [b]) (ts := rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
    exact lhs (p:=98) b rfl rfl rfl .done

def parsed : Parse web .Script [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 3
    refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.look rfl ?_) rfl .done
  refine Derivation.call (part := [a,dec,gt,b]) (ts := [term]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 9
    refine Derivation.call (part := [a,dec,gt,b]) (ts := [term]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact compare

def mask := [false,false,false,false,false]
theorem steps : Steps web .Script [] [] tokens tokens mask (roles .other parsed) := by
  iterate 5 refine .copy (fun h => Bool.noConfusion h.1) ?_
  exact .finish

open FormatControls

private def excluded : List NT :=
  [.WhiteSpace,.LineTerminator,.LineTerminatorSequence,.Comment,.HashbangComment,
   .MultiLineComment,.SingleLineComment,.HTMLCloseComment,.WhiteSpaceSequence,
   .SingleLineDelimitedCommentSequence,.SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,
   .SingleLineDelimitedComment,.NumericLiteral,.DecimalLiteral,.NonDecimalIntegerLiteral,
   .DecimalBigIntegerLiteral,.LegacyOctalIntegerLiteral,.DecimalIntegerLiteral,.BinaryIntegerLiteral,
   .OctalIntegerLiteral,.HexIntegerLiteral,.NonOctalDecimalIntegerLiteral,.DecimalDigit,
   .NonZeroDigit,.StringLiteral,.Template,.NoSubstitutionTemplate,.TemplateHead,
   .RegularExpressionLiteral,.TemplateSubstitutionTail,.TemplateMiddle,.TemplateTail]

theorem mark {p : CodePoint} (ok : Class.accepts .idStart p ∨ p = 62)
    (g : Goal) (rest : Source) : lexical web g.nt (p::rest) rest := by
  have common : Rule.mk [] [.call .CommonToken []] .always ∈ productions web g.nt := by
    cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  rcases ok with name|rfl
  all_goals refine ⟨Derivation.call (part := input [_]) (ts := input rest) common (by simp) ?_ rfl .done⟩
  · refine Derivation.call (part := input [p]) (ts := input rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact letter p name _ _
  · refine Derivation.call (part := input [62]) (ts := input rest)
      (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [62]) (ts := input rest)
      (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [62]) (ts := input rest)
      (r := ⟨[],[.chars [62]],.always⟩)
      (List.getElem_mem (l:=rulesOtherPunctuator) (n:=10) (by decide)) (by simp)
      (.chars (ps:=[62]) (ts:=input rest) rfl .done) rfl .done

private theorem word {p : CodePoint} (name : Class.accepts .idStart p ∨ p = 62)
    (closed : ParseFailure.Closed web excluded p) (rest : Source) (g : Goal) :
    Longest web g (p :: 32 :: rest) [p] (32::rest) ∧ ¬trivia web (p::32::rest) (32::rest) := by
  let src := p::32::rest
  have keep (suffix : Source) : ¬trivia web src suffix := by
    rintro (hit|hit|hit|hit|hit)
    all_goals exact ParseFailure.Closed.noLexical closed (by decide) hit
  have nonnumeric (suffix : Source) : ¬lexical web .NumericLiteral src suffix :=
    ParseFailure.Closed.noLexical closed (by decide)
  have recognized := mark name g (32::rest)
  let rows : LexicalRows web g.nt src := LexicalTotal.rows web (lexicalQuery web g.nt src)
  have nonempty : rows.val ≠ [] := by
    obtain ⟨_,m,_⟩ := (rows.endpoint _).mp recognized
    exact List.ne_nil_of_mem m
  let best := LexicalRows.maximum (g := g) rows nonempty
  have max := best.maximal _ recognized
  have parts : p :: 32 :: rest = best.chunk ++ best.rest := best.parts
  have lengths := congrArg List.length parts
  simp only [List.length_append,List.length_cons] at max lengths
  have positive : best.chunk ≠ [] := List.ne_nil_of_length_pos (by omega)
  have step : Longest web g src best.chunk best.rest :=
    ⟨parts,positive,best.recognized,best.maximal,fun h => False.elim (nonnumeric _ h)⟩
  refine ⟨⟨rfl,by simp,recognized,?_,fun h => False.elim (nonnumeric _ h)⟩,keep _⟩
  intro other hit
  have bound := best.maximal _ hit
  by_cases larger : 1 < best.chunk.length
  · have pos : best.chunk[1]? = some 32 := by
      rw [← List.getElem?_append_left (l₂ := best.rest) larger,← parts]; rfl
    have lit := white_inside Ecma262.Grammar.FormatControls.space_white step (keep _) (List.mem_of_getElem? pos)
    rcases lit with h|h|h|h
    all_goals exact False.elim (ParseFailure.Closed.noLexical closed (by decide) h)
  · simp only [List.length_cons]; omega

theorem scan : ∃ gs, Lexed web .Script [] [] true [] gs source tokens mask := by
  obtain ⟨r,t,afterA⟩ := StableGoal.context web .Script [] [a] false
  obtain ⟨u,v,afterDec⟩ := StableGoal.context web .Script [] [a,dec] false
  obtain ⟨w,x,afterGt⟩ := StableGoal.context web .Script [] [a,dec,gt] false
  obtain ⟨y,z,afterB⟩ := StableGoal.context web .Script [] [a,dec,gt,b] false
  obtain ⟨f,k,endCtx⟩ := StableGoal.context web .Script [] tokens false
  have decStep := decrement (g := chooseGoal false r t) (by cases r <;> cases t <;> decide)
    web [32,98,32,59,60,33,45,45,120]
  obtain ⟨aStep,ka⟩ := word (p:=97) (.inl rfl) rfl [45,45,62,32,98,32,59,60,33,45,45,120] .initial
  obtain ⟨gtStep,kg⟩ := word (p:=62) (.inr rfl) rfl [98,32,59,60,33,45,45,120] (chooseGoal false u v)
  obtain ⟨bStep,kb⟩ := word (p:=98) (.inl rfl) rfl [59,60,33,45,45,120] (chooseGoal false w x)
  have sem := BlockText.longest (p:=59) web [60,33,45,45,120] false y (.inl rfl) (by intro;contradiction)
  have semStep := StableGoal.longest (first:=false) (r:=y) (t:=false) rfl sem y z
  refine ⟨[(false,false),(r,t),(r,t),(u,v),(w,x),(w,x),(y,z),(y,z),(f,k)],?_⟩
  refine .emit (inserted:=false) (marks:=[false,false,false,false]) (.inl rfl)
    (by intro;contradiction) aStep ka ?_
  refine (whitespace Ecma262.Grammar.FormatControls.space_white (by intro;contradiction)).mpr ⟨afterA,?_⟩
  refine .emit (inserted:=false) (marks:=[false,false,false]) afterA
    (by intro;contradiction) decStep.1 decStep.2 ?_
  refine .emit (inserted:=false) (marks:=[false,false]) afterDec
    (by intro;contradiction) gtStep kg ?_
  refine (whitespace Ecma262.Grammar.FormatControls.space_white (by intro;contradiction)).mpr ⟨afterGt,?_⟩
  refine .emit (inserted:=false) (marks:=[false]) afterGt (by intro;contradiction) bStep kb ?_
  refine (whitespace Ecma262.Grammar.FormatControls.space_white (by intro;contradiction)).mpr ⟨afterB,?_⟩
  refine .emit (inserted:=false) (marks:=[]) afterB (by intro;contradiction)
    semStep (BlockText.notTrivia (.inl rfl)) ?_
  exact (open_asi (chunk:=[120]) (rest:=[]) enabled rfl trivial).mpr ⟨endCtx,.eof (.inl rfl)⟩

theorem accepted : RefinedText web .Script [] source (restoreSpans mask (root parsed)) := by
  obtain ⟨_,read⟩ := scan
  exact .parsed read parsed steps ⟨.unchanged,rfl⟩

end Operators

end Checks.HTMLComments
