module

public import Ecma262.Grammar.JSONScript.Steps
public import Ecma262.Grammar.JSONScript.Projection

@[expose] public section

namespace Ecma262.Grammar.JSONReader
open Runtime.JSON JSONScript JSONScript.Lexical JSONScript.Quoted
open Projection (Valid ValidTokens cons_valid)

variable {choice : NumericText.Choice}

/-- Each ECMA-404 token is kept together with its original source
whitespace. The pending trivia before end of input belongs to ')'. -/
structure Input (choice : NumericText.Choice) where
  pending : Source
  token : Parser.Token
  valid : Valid choice token

def numberSpan (pending : Source) (us : Units) : Stream :=
  if us.head? = some 45 then [tok pending [45],tok [] (us.tail.map UTF16.single)]
  else [tok pending (us.map UTF16.single)]

def span (pending : Source) : Parser.Token → Stream
  | .leftSquare => [tok pending [91]]
  | .rightSquare => [tok pending [93]]
  | .leftBrace => [tok pending [123]]
  | .rightBrace => [tok pending [125]]
  | .colon => [tok pending [58]]
  | .comma => [tok pending [44]]
  | .literal source (.number _) => numberSpan pending source.val
  | .literal source (.string _) => [tok pending (points source.val)]
  | .literal source _ => [tok pending (source.val.map UTF16.single)]

def Input.span (x : Input choice) := JSONReader.span x.pending x.token
def expand (xs : List (Input choice)) : Stream := xs.flatMap Input.span

def width : Parser.Token → Nat
  | .literal s _ => s.val.length
  | _ => 1

def whitespace (u : Unit16) := [9,10,13,32].contains u.val

def locate (pending : Source) (us : Units) (ts : JSONText.Tokens) (h : ValidTokens choice ts) :
    List (Input choice) × Source :=
  match ts with
  | [] => ([],pending ++ points us)
  | t :: more =>
    let leading := pending ++ (us.takeWhile whitespace).map UTF16.single
    let rest := locate [] ((us.dropWhile whitespace).drop (width t)) more (cons_valid h).2
    (⟨leading,t,(cons_valid h).1⟩ :: rest.1,rest.2)

theorem locate_originals (pending : Source) (us : Units) (ts : JSONText.Tokens) (h : ValidTokens choice ts) :
    (locate pending us ts h).1.map Input.token = ts := by
  induction ts generalizing us pending with
  | nil => rfl
  | cons t ts ih => simp only [locate,List.map_cons,ih]

def Aligned (pending src : Source) (ts : JSONText.Tokens) (tokens : Stream) (last : Source) : Prop :=
  Correspond {} ts tokens ∧ Trail pending src (tokens ++ [tok last [41],tok [] [59]])

namespace Aligned

variable {pending rest last : Source} {xs : JSONText.Tokens} {ts : Stream}

theorem emit (chunk : Source) (step : Emitted false chunk rest)
    (piece : Piece {} x [tok pending chunk])
    (next : Aligned [] rest xs ts last) :
    Aligned pending (chunk ++ rest) (x::xs) (tok pending chunk :: ts) last :=
  ⟨.cons piece next.1,.emit step next.2⟩

theorem end_suffix (pending : Source) : Aligned pending [41,59] [] [] pending := by
  have right : Emitted false [41] [59] :=
    mark (i := 2) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  have semi : Emitted false [59] [] :=
    mark (i := 7) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  exact ⟨.nil,.emit right (.emit semi .done)⟩
theorem punctuate (m : JSONText.Structural u x) (pending : Source)
    (next : Aligned [] rest xs ts last) : Aligned pending (UTF16.single u :: rest) (x::xs) (span pending x ++ ts) last := by
  cases m with
  | leftSquare =>
    refine emit [91] ?_ (.leftSquare rfl) next
    exact mark (i := 3) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  | rightSquare =>
    refine emit [93] ?_ (.rightSquare rfl) next
    exact mark (i := 4) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  | leftBrace =>
    refine emit [123] ?_ (.leftBrace rfl) next
    exact mark (i := 0) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  | rightBrace => exact emit [125] (right_brace _) (.rightBrace rfl) next
  | colon =>
    refine emit [58] ?_ (.colon rfl) next
    exact mark (i := 36) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  | comma =>
    refine emit [44] ?_ (.comma rfl) next
    exact mark (i := 8) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false

theorem emit_string {s source : JSString} (body : JSONText.Body tail s.val)
    (spell : source.val = 34 :: tail) (pending : Source) (next : Aligned [] rest xs ts last) :
    Aligned pending (points (34 :: tail) ++ rest) (.literal source (.string s)::xs)
      (span pending (.literal source (.string s)) ++ ts) last := by
  simp only [span,spell]
  obtain ⟨parse,recognized,maximal⟩ := string_token body rest
  refine emit (points (34::tail)) ?_ (.string ?_ ?_ parse) next
  · change lexical {} .StringLiteral (points (34 :: tail) ++ rest) rest at recognized
    change ∀ other, lexical {} .StringLiteral (points (34 :: tail) ++ rest) other →
      rest.length ≤ other.length at maximal
    rw [points_ascii _ _ (by decide)] at recognized maximal ⊢
    exact emit_literal (p := 34) (nt := .StringLiteral) (by decide) rfl
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) recognized maximal (by intro h; contradiction)
  · change (points (34 :: tail)).flatMap UTF16.encode = source.val
    simp only [points,List.flatMap_map,UTF16.scan_roundtrip,spell]
  · change points (34::tail) = points source.val
    rw [spell]

theorem emit_number (s : JSString) (n : Number) (pending : Source)
    (form : JSONText.NumberSyntax (s.val.map Fin.val)) (sep : Separated rest)
    (next : Aligned [] rest xs ts last) :
    Aligned pending (s.val.map UTF16.single ++ rest) (.literal s (.number n)::xs)
      (numberSpan pending s.val ++ ts) last := by
  generalize spell : s.val = us at *
  generalize h : us.map Fin.val = ds at form
  cases form with
  | positive body =>
    have good : JSONText.Unsigned ((us.map UTF16.single).map Fin.val) := by
      rwa [(unit_source us).2,h]
    obtain ⟨parse,step⟩ := number_step _ good sep
    have noMinus : us.head? ≠ some 45 := by
      obtain ⟨d,ds,eq,digit,upper⟩ := body.head
      cases us with
      | nil => simp
      | cons u us =>
        have key := (List.cons.inj (h.trans eq)).1
        intro minus
        cases minus
        change 45 = d at key
        omega
    rw [numberSpan,ite_eq_right noMinus]
    exact emit _ step (.number ((unit_source us).1.trans spell.symm) parse) next
  | negative body =>
    cases us with
    | nil => contradiction
    | cons u us =>
      obtain ⟨head,tail⟩ := List.cons.inj h
      have same : u = 45 := Fin.ext head
      subst u
      have good : JSONText.Unsigned ((us.map UTF16.single).map Fin.val) := by
        rwa [(unit_source us).2,tail]
      obtain ⟨parse,step⟩ := number_step _ good sep
      have minus : Emitted false [45] (us.map UTF16.single ++ rest) := by
        refine mark (i := 18) (by decide) rfl (by decide) (by decide) ?_ false
        intro _
        obtain ⟨p,ps,eq,mem⟩ := digit_head good
        exact ⟨p,ps ++ rest,by rw [eq];rfl,mem⟩
      obtain ⟨align,scan⟩ := next
      have piece : Piece {} (.literal s (.number n))
          [tok pending [45],tok [] (us.map UTF16.single)] :=
        .negative rfl (by simp [tok,spell,(unit_source us).1]) rfl parse
      exact ⟨.cons piece align,
        .emit minus (.emit step scan)⟩

theorem emit_word (form : JSONText.Bare choice source v) (sep : Separated rest)
    (pending : Source) (next : Aligned [] rest xs ts last) :
    Aligned pending (source.val.map UTF16.single ++ rest) (.literal source v :: xs)
      (span pending (.literal source v) ++ ts) last := by
  cases form with
  | null =>
    obtain ⟨parse,h,max⟩ := null_token rest sep
    refine emit [110,117,108,108] ?_ (.null rfl parse) next
    exact emit_literal (nt := .IdentifierName) (by decide) rfl (.head _) h max (fun _ => sep)
  | trueWord =>
    obtain ⟨parse,h,max⟩ := true_token rest sep
    refine emit [116,114,117,101] ?_ (.boolean rfl parse) next
    exact emit_literal (nt := .IdentifierName) (by decide) rfl (.head _) h max (fun _ => sep)
  | falseWord =>
    obtain ⟨parse,h,max⟩ := false_token rest sep
    refine emit [102,97,108,115,101] ?_ (.boolean rfl parse) next
    exact emit_literal (nt := .IdentifierName) (by decide) rfl (.head _) h max (fun _ => sep)
  | number num _ => exact emit_number _ _ pending num sep next


theorem blank {u : Unit16} (space : JSONText.White u) (p : Source) (us : Units)
    (ts : JSONText.Tokens) (valid : ValidTokens choice ts) :
    locate p (u::us) ts valid = locate (p ++ [UTF16.single u]) us ts valid := by
  have small : u.val < 128 := by simp [JSONText.White] at space; omega
  have flag : whitespace u = true := List.contains_iff_mem.mpr space
  cases ts with
  | nil => simp [locate,points_ascii _ _ small]
  | cons t ts =>
    simp only [locate,List.takeWhile,List.dropWhile,flag,List.map_cons,
      List.append_assoc,List.singleton_append]

theorem start (pending : Source) {body : Units} (us : Units) (token : Parser.Token)
    (valid : ValidTokens choice (token :: xs)) (size : width token = body.length)
    (nonempty : body ≠ []) (first : ∀ u rest, body = u::rest → whitespace u = false) :
    locate pending (body ++ us) (token::xs) valid =
      let more := locate [] us xs (cons_valid valid).2
      (⟨pending,token,(cons_valid valid).1⟩ :: more.1,more.2) := by
  have no : (body ++ us).takeWhile whitespace = [] ∧
      (body ++ us).dropWhile whitespace = body ++ us := by
    cases body with
    | nil => contradiction
    | cons u xs => simp [first _ _ rfl]
  simp only [locate,no.1,no.2,List.map_nil,List.append_nil,size,List.drop_left]

theorem aligned (scan : JSONText.Scan choice units originals) (pending : Source)
    (valid : ValidTokens choice originals) :
    let result := locate pending units originals valid
    Aligned pending (points units ++ [41,59]) originals (expand result.1) result.2 := by
  induction scan generalizing pending with
  | nil =>
    simp only [locate,points,UTF16.scan,List.map_nil,List.append_nil]
    exact end_suffix pending
  | @whitespace u xs ts allowed _ ih =>
    have small : u.val < 128 := by simp [JSONText.White] at allowed; omega
    rw [blank allowed,points_ascii _ _ small,List.cons_append]
    obtain ⟨align,next⟩ := ih (pending ++ [UTF16.single u]) valid
    obtain ⟨step,skip⟩ := Lexical.whitespace (p := UTF16.single u) allowed (points xs ++ [41,59])
    have first : Starter [UTF16.single u] := by
      refine ⟨_,_,rfl,?_⟩
      change u.val ∈ starts
      simp [JSONText.White] at allowed
      rcases allowed with h|h|h|h <;> rw [h] <;> decide
    exact ⟨align,.discard first step skip next⟩
  | @punctuation u token us ts mark _ ih =>
    have small : u.val < 128 := by cases mark <;> decide
    have size : width token = [u].length := by cases mark <;> rfl
    have first : ∀ v rest, [u] = v :: rest → whitespace v = false := by
      intro v rest eq
      cases eq
      cases mark <;> rfl
    rw [points_ascii _ _ small,List.cons_append]
    rw [show u :: us = [u] ++ us from rfl,start _ _ _ _ size (by simp) first]
    exact punctuate mark pending (ih [] _)
  | @string tail us ts src s body spell _ ih =>
    rw [points_quote body,List.append_assoc]
    rw [start _ _ _ _ (by simp [width,spell]) (by simp) (by rintro u rest eq; cases eq; rfl)]
    exact emit_string body spell pending (ih [] _)
  | @bare src v us ts form sep _ ih =>
    rw [points_word _ _ (bare_small form),List.append_assoc]
    have first : ∀ u rest, src.val = u :: rest → whitespace u = false := by
      intro u rest eq
      have no := form.clear u (by simp [eq])
      exact Bool.eq_false_iff.mpr (fun h => no (.inr (.inl (List.contains_iff_mem.mp h))))
    rw [start _ _ _ _ rfl form.nonempty first]
    exact emit_word form (separated sep) pending (ih [] _)

end Aligned

def scriptTokens (items : List (Input choice)) (last : Source) :=
  tok [] [40] :: (expand items ++ [tok last [41],tok [] [59]])

structure ScanProof (s : JSString) (ts : Stream) : Prop where
  raw : rawTokens ts = Script.wrapped s
  contextual : ∃ gs, ASI.Lexed {} .Script [] [] true [] gs (Script.wrapped s) ts
    (List.replicate ts.length false)
  steps : ∀ parse : Parse {} .Script [] ts,
    ASI.Steps {} .Script [] [] ts ts (List.replicate ts.length false) (ASI.roles .other parse)

theorem scanned {s : JSString} (scan : JSONText.Scan choice s.val originals)
    (valid : ValidTokens choice originals) :
    let result := locate [] s.val originals valid
    ScanProof s (scriptTokens result.1 result.2) := by
  obtain ⟨align,trail⟩ := Aligned.aligned scan [] valid
  have left : Emitted true [40] (UTF16.stringToCodePoints s ++ [41,59]) :=
    mark (i := 1) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) true
  have clean : Clean [tok [] [40]] := by
    intro t h
    obtain rfl := List.mem_singleton.mp h
    exact left.starter
  obtain ⟨gs,next⟩ := trail.lexed clean
  dsimp only [scriptTokens]
  constructor
  · change 40 :: rawTokens (_ ++ _) = _
    rw [trail.reconstruct]
    rfl
  · refine ⟨(false,false)::gs,?_⟩
    rw [List.length_cons,List.replicate_succ]
    exact .emit (inserted := false) (.inl rfl) (by intro h; contradiction)
      left.longest left.token next
  · exact written_steps align (clean_append trail.clean).1 rfl rfl rfl

end Ecma262.Grammar.JSONReader
