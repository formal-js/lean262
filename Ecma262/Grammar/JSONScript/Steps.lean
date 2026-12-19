module

public import Ecma262.Grammar.JSONScript.Contexts
public import Ecma262.Grammar.JSONScript.Projection

@[expose] public section

namespace Ecma262.Grammar.JSONScript
open ASI Runtime.JSON
namespace Lexical

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- A necessary condition for the spelling of every JSON or wrapper
token. Of the words relevant to restricted productions, only `throw`
and `--` share a starter with the tokens of a wrapped JSON text. -/
def plain : List Nat → Bool
  | [] => false
  | p::ps => starts.contains p && !(p == 116 && ps == [104,114,111,119]) &&
    !(p == 45 && ps == [45])

def Plain (ts : Stream) : Prop := ∀ t ∈ ts, plain (t.text.map Fin.val)

theorem plain_append : Plain (xs ++ ys) ↔ Plain xs ∧ Plain ys := by
  simp [Plain,List.mem_append,or_imp,forall_and]

theorem plain_cons : Plain (t :: ts) ↔ plain (t.text.map Fin.val) ∧ Plain ts := by
  simp [Plain]

theorem fixed_word (m : Match [.chars w] ps []) : ps.map Fin.val = w := by
  obtain ⟨d⟩ := m
  generalize e : input ps = ys at d
  cases d with
  | chars h next =>
    cases next
    rw [show input [] = [] from rfl,List.append_nil] at e
    have eq := congrArg spelling e
    rw [StringNumeric.spell_input,StringNumeric.spell_input] at eq
    exact eq.trans h

theorem fixed_plain (parse : Nonempty (Parse {} nt [] (input ps)))
    (fixed : ∀ r ∈ productions {} nt, ∃ w, r.rhs = [.chars w] ∧ plain w) :
    plain (ps.map Fin.val) := by
  obtain ⟨r,mem,h⟩ := inspect (nt := nt) (xs := ps) (ys := []) parse
  obtain ⟨w,eq,ok⟩ := fixed _ mem
  rw [eq] at h
  rwa [fixed_word h]

theorem lexical_plain (parse : Nonempty (Parse {} nt [] (input ps)))
    (first : Starter ps) (a : possible nt 45 = false) (b : possible nt 116 = false) :
    plain (ps.map Fin.val) := by
  obtain ⟨p,ps,rfl,hp⟩ := first
  have h := starts_lexical (nt := nt) (ps := ps) (rest := []) hp parse
  have n45 : p.val ≠ 45 := by intro eq; rw [eq,a] at h; contradiction
  have n116 : p.val ≠ 116 := by intro eq; rw [eq,b] at h; contradiction
  simp [plain,hp,n45,n116]

theorem plain_piece (piece : Piece {} x tokens) (clean : Clean tokens) : Plain tokens := by
  cases piece with
  | null _ parse =>
    rw [plain_cons]
    refine ⟨fixed_plain parse ?_,by simp [Plain]⟩
    intro r mem
    change r ∈ rulesNullLiteral at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,rfl,by decide⟩
  | boolean _ parse =>
    rw [plain_cons]
    refine ⟨fixed_plain parse ?_,by simp [Plain]⟩
    intro r mem
    change r ∈ rulesBooleanLiteral at mem
    simp [rulesBooleanLiteral] at mem
    rcases mem with rfl|rfl <;> exact ⟨_,rfl,by decide⟩
  | negative sign _ _ parse =>
    rw [plain_cons,plain_cons,sign]
    exact ⟨by decide,lexical_plain parse (clean _ (.tail _ (.head _))) (by decide) (by decide),
      by simp [Plain]⟩
  | number _ parse | string _ _ parse =>
    rw [plain_cons]
    exact ⟨lexical_plain parse (clean _ (.head _)) (by decide) (by decide),by simp [Plain]⟩
  | leftSquare h | rightSquare h | leftBrace h | rightBrace h | colon h | comma h =>
    rw [plain_cons,h]
    exact ⟨by decide,by simp [Plain]⟩

theorem plain_tokens (h : Correspond {} xs ts) (clean : Clean ts) : Plain ts := by
  induction h with
  | nil => simp [Plain]
  | cons piece _ ih =>
    obtain ⟨head,tail⟩ := clean_append clean
    exact plain_append.mpr ⟨plain_piece piece head,ih tail⟩

/-- Which grammar symbols can block a route into a no-LineTerminator
restriction over a prefix of JSON? Await-using heads require an initial
`await` token even when their binding list is still incomplete. -/
def blocked : Atom → Bool
  | .word s => !plain s
  | .call nt _ => nt == .CoverAwaitExpressionAndAwaitUsingDeclarationHead
  | _ => false

def blockedWord : Atom → Bool
  | .word s => !plain s
  | _ => false

def noGap : Atom → List Atom → Bool
  | .noLT,as => as.head?.any blockedWord
  | .opt a,_ => noGap a []
  | _,_ => true

def guarded : List Atom → Bool
  | [] => true
  | a::as => noGap a as && (blocked a || guarded as)

theorem guarded_rules (nt : NT) :
    (productions {} nt).all (fun r => guarded r.rhs) = true := by
  cases nt <;> rfl

theorem crossed {suffix : Stream} (h : Plain part)
    (past : Derives {} env [a] (part ++ suffix) suffix) : blocked a = false := by
  cases a <;> try rfl
  · obtain ⟨d⟩ := past
    generalize eq : part ++ suffix = src at d
    cases d with
    | word spell next =>
      cases next
      rename_i t
      have same : part = [t] := List.append_cancel_right (show part ++ suffix = [t] ++ suffix from eq)
      subst part
      have ok := h t (.head _)
      rw [spell] at ok
      simp [blocked,ok]
  · rename_i nt args
    by_cases eq : nt = .CoverAwaitExpressionAndAwaitUsingDeclarationHead
    · subst nt
      obtain ⟨d⟩ := past
      generalize e : part ++ suffix = src at d
      cases d with
      | call rule _ sub _ next =>
        cases next
        rename_i r chunk _ _
        change r ∈ rulesCoverAwaitExpressionAndAwaitUsingDeclarationHead at rule
        obtain rfl := List.mem_singleton.mp rule
        have same := List.append_cancel_right e
        subst part
        generalize e' : chunk ++ suffix = full at sub
        cases sub with
        | word spell tail =>
          rename_i t
          obtain ⟨us,rest⟩ := tail.suffix
          rw [rest] at e'
          have eq : chunk = t::us := List.append_cancel_right e'
          subst chunk
          have ok := h t (.head _)
          rw [spell] at ok
          contradiction
    · simp [blocked,eq]

theorem word_unreachable (h : plain (t.text.map Fin.val))
    (notPlain : blockedWord a)
    (path : Reaches {} t rest env parent [a] [] role false kind) : False := by
  cases a <;> try contradiction
  generalize e : ([] : Stream) = before at path
  cases path with
  | word eq =>
    rw [eq] at h
    simp [blockedWord,h] at notPlain
  | prior _ next => cases next

theorem no_restriction (path : Reaches {} t rest env parent body before role gap kind)
    (head : plain (t.text.map Fin.val)) (safe : guarded body) (prior : Plain before) : gap = false := by
  induction path with
  | word | token => rfl
  | prior past _ ih =>
    obtain ⟨head,tail⟩ := plain_append.mp prior
    have ok := (Bool.and_eq_true_iff.mp safe).2
    rw [crossed head past] at ok
    exact ih ok tail
  | take _ ih =>
    have ok := (Bool.and_eq_true_iff.mp safe).1
    simp only [noGap] at ok
    exact ih (by simp [guarded,ok]) prior
  | call rule _ _ _ ih => exact ih (List.all_eq_true.mp (guarded_rules _) _ rule) prior
  | restricted first _ =>
    have no := (Bool.and_eq_true_iff.mp safe).1
    exact (word_unreachable head no first).elim

theorem copy (prior : Plain before) (rest : Plain tokens)
    (count : rs.length = tokens.length) :
    Steps {} .Script [] before tokens tokens (List.replicate tokens.length false) rs := by
  induction tokens generalizing before rs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp count
    exact .finish
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := plain_cons.mp rest
    cases rs with
    | nil => contradiction
    | cons role rs =>
      rw [List.length_cons,List.replicate_succ]
      refine .copy ?_ (ih (plain_append.mpr ⟨prior,plain_cons.mpr ⟨head,by simp [Plain]⟩⟩)
        tail (Nat.succ.inj count))
      rintro ⟨_,⟨_,_,path⟩,_⟩
      have := no_restriction path head rfl prior
      contradiction

theorem written_steps {semi : Token} (align : Correspond {} xs tokens) (clean : Clean tokens)
    (left : lp.text.map Fin.val = [40]) (right : rp.text.map Fin.val = [41])
    (last : semi.text.map Fin.val = [59])
    (parse : Parse {} .Script [] (lp :: (tokens ++ [rp,semi]))) :
    Steps {} .Script [] [] (lp :: (tokens ++ [rp,semi])) (lp :: (tokens ++ [rp,semi]))
      (List.replicate (lp :: (tokens ++ [rp,semi])).length false) (roles .other parse) := by
  refine copy (by simp [Plain]) ?_ (by simpa using roles_count parse .other)
  rw [plain_cons,plain_append,plain_cons,plain_cons,left,right,last]
  exact ⟨by decide,plain_tokens align clean,by decide,by decide,by simp [Plain]⟩

end Lexical

open Lexical

/-- The complete scanner and automatic-semicolon-insertion witnesses,
for every choice of Script parse on these tokens. No restricted
production can reach a JSON token across a line terminator. Every token
is already allowed in the completed derivation, and end-of-input is
complete, so the mask records no insertions. -/
theorem tokenize_steps {choice : NumericText.Choice} {s : JSString} {ts : JSONText.Tokens}
    (scan : JSONText.Scan choice s.val ts) :
    ∃ (goals : List (Bool × Bool)) (tokens : Stream) (lp rp semi : Token),
      Correspond {} ts tokens ∧ lp.text.map Fin.val = [40] ∧ rp.text.map Fin.val = [41] ∧
      semi.text.map Fin.val = [59] ∧
      Lexed {} .Script [] [] true [] goals (Script.wrapped s) (lp :: (tokens ++ [rp,semi]))
        (List.replicate (lp :: (tokens ++ [rp,semi])).length false) ∧
      rawTokens (lp :: (tokens ++ [rp,semi])) = Script.wrapped s ∧
      ∀ parse : Parse {} .Script [] (lp :: (tokens ++ [rp,semi])),
        Steps {} .Script [] [] (lp :: (tokens ++ [rp,semi])) (lp :: (tokens ++ [rp,semi]))
          (List.replicate (lp :: (tokens ++ [rp,semi])).length false) (roles .other parse) := by
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,lex,raw,clean⟩ :=
    contextual_tokens_clean (s := s) scan
  exact ⟨gs,tokens,lp,rp,semi,align,left,right,last,lex,raw,written_steps align clean left right last⟩

theorem lexed_script (ok : Parser.document choice s = some tree) :
    ∃ (gs : List (Bool × Bool)) (tokens : Stream) (parse : Parse {} .Script [] tokens),
      Lexed {} .Script [] [] true [] gs (Script.wrapped s) tokens
        (List.replicate tokens.length false) ∧
      Steps {} .Script [] [] tokens tokens (List.replicate tokens.length false)
        (roles .other parse) ∧ rawTokens tokens = Script.wrapped s := by
  obtain ⟨ts,scan,expr⟩ := (JSONText.document_tree _ _ _).mp ok
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,lexed,raw,steps⟩ := tokenize_steps (s := s) scan
  obtain ⟨parse⟩ := wrapped expr align left right last
  exact ⟨gs,_,parse,lexed,steps parse,raw⟩

/-- All the obligations refer to *one and the same* witness, so switching
to the real lexical contexts and respecting automatic semicolon insertion
does not change the projected tree. -/
def Contextual (w : Script.Witness s) : Prop :=
  w.config = {} ∧
  Lexed w.config .Script [] [] true [] w.contexts (Script.wrapped s) w.tokens
    (List.replicate w.tokens.length false) ∧
  Steps w.config .Script [] [] w.tokens w.tokens (List.replicate w.tokens.length false)
    (roles .other w.derivation) ∧ rawTokens w.tokens = Script.wrapped s

theorem contextual_document (doc : Parser.document choice s = some tree) :
    ∃ w : Script.Witness s, Contextual w ∧ Script.project choice (root w.derivation) = some tree := by
  obtain ⟨ts,scan,expr⟩ := (JSONText.document_tree _ _ _).mp doc
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,lexed,raw,steps⟩ :=
    tokenize_steps (s := s) scan
  obtain ⟨_,correct⟩ := Projection.correct expr align (Projection.valid_scan scan)
  obtain ⟨p,proof⟩ := Projection.wrap left right last correct.2
  exact ⟨⟨{},rfl,gs,_,lexed.scan,p⟩,⟨rfl,lexed,steps p,raw⟩,proof⟩

theorem contextual_text (r : Runtime.Realm) (s : JSString)
    (text : JSONText.Text (UTF16.stringToCodePoints s)) :
    ∃ w : Script.Witness s, Contextual w ∧ Script.checked r s w = parseJSON r s := by
  obtain ⟨tree,doc⟩ := (JSONText.exact r.options.roundUp s).mpr text
  obtain ⟨w,ctx,proof⟩ := contextual_document doc
  exact ⟨w,ctx,Script.agree r s w tree proof doc⟩

end Ecma262.Grammar.JSONScript
