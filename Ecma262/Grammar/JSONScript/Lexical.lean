module

public import Ecma262.Grammar.JSONScript.Lexical.First
public import Ecma262.Grammar.JSONScript.Structure
public import Ecma262.Grammar.JSONScript.Number
public import Ecma262.Grammar.JSONScript.Keyword
public import Ecma262.Grammar.JSONScript.String

@[expose] public section

namespace Ecma262.Grammar.JSONScript
open Runtime.JSON
namespace Lexical
open Quoted

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- A closing quote is a UTF-16 boundary even if preceded by a lone
leading surrogate. No assertion about the well-formedness of the string
is needed. -/
theorem quote_split (us xs : Units) :
    UTF16.scan (us ++ 34::xs) = UTF16.scan (us ++ [34]) ++ UTF16.scan xs := by
  have last : UTF16.scan (34::xs) = UTF16.readOne 34 :: UTF16.scan xs := by
    cases xs with
    | nil => rfl
    | cons v xs =>
      have h : ¬ (UTF16.lead 34 ∧ UTF16.trail v) := fun ok => (by decide : ¬ UTF16.lead 34) ok.1
      simp [UTF16.scan,h]
  induction us using UTF16.scan.induct with
  | case1 => exact last
  | case2 u =>
    have h : ¬ (UTF16.lead u ∧ UTF16.trail 34) := fun ok => (by decide : ¬ UTF16.trail 34) ok.2
    simp only [List.cons_append,List.nil_append,UTF16.scan,h,↓reduceDIte,last]
  | case3 u v rest h ih =>
    simp only [List.cons_append,UTF16.scan,h,true_and,↓reduceDIte,ih]
  | case4 u v rest h ih =>
    simp only [List.cons_append] at *
    simp only [UTF16.scan,h,↓reduceDIte,ih,List.cons_append]

theorem body_end (h : JSONText.Body xs ys) : ∃ us, xs = us ++ [34] := by
  induction h with
  | close => exact ⟨[],rfl⟩
  | plain _ _ ih =>
    obtain ⟨us,rfl⟩ := ih
    exact ⟨_ :: us,rfl⟩
  | escape _ _ _ ih =>
    obtain ⟨us,rfl⟩ := ih
    exact ⟨92 :: _ :: us,rfl⟩
  | unicode _ _ ih =>
    obtain ⟨us,rfl⟩ := ih
    exact ⟨92 :: 117 :: _ :: _ :: _ :: _ :: us,rfl⟩

theorem points_quote (h : JSONText.Body tail ys) (rest : Units) :
    points ((34 :: tail) ++ rest) = points (34 :: tail) ++ points rest := by
  obtain ⟨us,rfl⟩ := body_end h
  unfold points
  rw [show (34 :: (us ++ [34]) : Units) = (34 :: us) ++ [34] by rfl,List.append_assoc,
    List.singleton_append,quote_split,List.map_append]

theorem points_word (us rest : Units) (small : ∀ u ∈ us, u.val < 128) :
    points (us ++ rest) = us.map UTF16.single ++ points rest := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.cons_append,points_ascii _ _ (small u (.head _)),List.map_cons]
    exact congrArg _ (ih (fun v h => small v (.tail _ h)))

theorem separated (sep : JSONText.Delimited xs) : Separated (points xs ++ [41,59]) := by
  cases xs with
  | nil => exact ⟨41,[59],rfl,by decide⟩
  | cons u us =>
    have bound : u.val ∈ separators := by
      rcases sep with eq | white | ⟨tok,structural⟩
      · rw [eq]; decide
      · simp [JSONText.White] at white
        rcases white with a|a|a|a <;> rw [a] <;> decide
      · cases structural <;> decide
    have small : u.val < 128 := by simp [separators] at bound; omega
    rw [points_ascii _ _ small]
    exact ⟨UTF16.single u,_,rfl,bound⟩

def tok (pending chunk : Source) : Token := ⟨chunk,containsLT pending,pending⟩

/-- The inductive suffix invariant retains all trivia, including any
line terminators before the right parenthesis. -/
def Suffix (pending src : Source) (ts : JSONText.Tokens) : Prop :=
  ∃ (tokens : Stream) (rp semi : Token),
    Correspond {} ts tokens ∧ rp.text.map Fin.val = [41] ∧ semi.text.map Fin.val = [59] ∧
    Trail pending src (tokens ++ [rp,semi])

theorem emit (chunk : Source) (step : Emitted false chunk rest)
    (piece : Piece {} x [tok pending chunk])
    (next : Suffix [] rest xs) : Suffix pending (chunk ++ rest) (x::xs) := by
  obtain ⟨ts,rp,semi,align,right,last,scan⟩ := next
  exact ⟨_,rp,semi,.cons piece align,right,last,.emit step scan⟩

theorem end_suffix (pending : Source) : Suffix pending [41,59] [] := by
  have right : Emitted false [41] [59] :=
    mark (i := 2) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  have semi : Emitted false [59] [] :=
    mark (i := 7) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  exact ⟨[],tok pending [41],tok [] [59],.nil,rfl,rfl,
    .emit right (.emit semi .done)⟩

theorem punctuate (m : JSONText.Structural u x) (pending : Source)
    (next : Suffix [] rest xs) : Suffix pending (UTF16.single u :: rest) (x::xs) := by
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
    (spell : source.val = 34 :: tail) (pending : Source) (next : Suffix [] rest xs) :
    Suffix pending (points (34 :: tail) ++ rest) (.literal source (.string s)::xs) := by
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

theorem bare_small (form : JSONText.Bare choice s v) (u : Unit16) (mem : u ∈ s.val) :
    u.val < 128 := by
  cases form with
  | null =>
    change u ∈ ([110,117,108,108] : Units) at mem
    simp at mem; rcases mem with rfl | rfl | rfl | rfl <;> decide
  | trueWord =>
    change u ∈ ([116,114,117,101] : Units) at mem
    simp at mem; rcases mem with rfl | rfl | rfl | rfl <;> decide
  | falseWord =>
    change u ∈ ([102,97,108,115,101] : Units) at mem
    simp at mem; rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide
  | number num _ =>
    have ch := num.clear u.val (List.mem_map_of_mem mem)
    simp at ch
    omega

theorem digit_head {chunk : Source} (form : JSONText.Unsigned (chunk.map Fin.val)) :
    ∃ (p : CodePoint) (ps : Source), chunk = p::ps ∧ p.val ∈ digits := by
  cases chunk with
  | nil => cases form
  | cons p ps =>
    refine ⟨p,ps,rfl,?_⟩
    generalize h : List.map Fin.val (p :: ps) = xs at form
    cases form with
    | zero t => rw [(List.cons.inj h).1]; decide
    | positive a b c =>
      rw [(List.cons.inj h).1]
      simp [digits]
      omega

theorem number_start : digits.all (fun n => visible n && family n == .NumericLiteral) := by
  decide +kernel

theorem number_step (chunk : Source) (form : JSONText.Unsigned (chunk.map Fin.val))
    (sep : Separated rest) :
    Nonempty (Parse {} .NumericLiteral [] (input chunk)) ∧ Emitted false chunk rest := by
  obtain ⟨p,ps,rfl,hp⟩ := digit_head form
  obtain ⟨parse,recognized,maximal⟩ := number_token (p::ps) form rest sep
  have first := List.all_eq_true.mp number_start _ hp
  simp only [Bool.and_eq_true,beq_iff_eq] at first
  exact ⟨parse,emit_literal first.1 first.2 (.tail _ (.tail _ (.tail _ (.head _))))
    recognized maximal (fun _ => sep)⟩

theorem emit_number (s : JSString) (n : Number) (pending : Source)
    (form : JSONText.NumberSyntax (s.val.map Fin.val)) (sep : Separated rest)
    (next : Suffix [] rest xs) :
    Suffix pending (s.val.map UTF16.single ++ rest) (.literal s (.number n)::xs) := by
  generalize spell : s.val = us at *
  generalize h : us.map Fin.val = ds at form
  cases form with
  | positive body =>
    have good : JSONText.Unsigned ((us.map UTF16.single).map Fin.val) := by
      rwa [(unit_source us).2,h]
    obtain ⟨parse,step⟩ := number_step _ good sep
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
      obtain ⟨ts,rp,semi,align,right,last,scan⟩ := next
      have piece : Piece {} (.literal s (.number n))
          [tok pending [45],tok [] (us.map UTF16.single)] :=
        .negative rfl (by simp [tok,spell,(unit_source us).1]) rfl parse
      exact ⟨_,rp,semi,.cons piece align,right,last,
        .emit minus (.emit step scan)⟩

theorem emit_word (form : JSONText.Bare choice source v) (sep : Separated rest)
    (pending : Source) (next : Suffix [] rest xs) :
    Suffix pending (source.val.map UTF16.single ++ rest) (.literal source v :: xs) := by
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

theorem suffix (scan : JSONText.Scan choice us ts) (pending : Source) :
    Suffix pending (points us ++ [41,59]) ts := by
  induction scan generalizing pending with
  | nil => exact end_suffix pending
  | @whitespace u xs ts allowed _ ih =>
    have small : u.val < 128 := by simp [JSONText.White] at allowed; omega
    rw [points_ascii _ _ small,List.cons_append]
    obtain ⟨tokens,rp,semi,align,right,last,next⟩ := ih (pending ++ [UTF16.single u])
    obtain ⟨step,skip⟩ := whitespace (p := UTF16.single u) allowed (points xs ++ [41,59])
    have first : Starter [UTF16.single u] := by
      refine ⟨_,_,rfl,?_⟩
      change u.val ∈ starts
      simp [JSONText.White] at allowed
      rcases allowed with h|h|h|h <;> rw [h] <;> decide
    exact ⟨tokens,rp,semi,align,right,last,.discard first step skip next⟩
  | @punctuation u tok xs ts m _ ih =>
    have small : u.val < 128 := by cases m <;> decide
    rw [points_ascii _ _ small,List.cons_append]
    exact punctuate m pending (ih [])
  | string body spell _ ih =>
    rw [points_quote body,List.append_assoc]
    exact emit_string body spell pending (ih [])
  | bare form sep _ ih =>
    rw [points_word _ _ (bare_small form),List.append_assoc]
    exact emit_word form (separated sep) pending (ih [])

end Lexical

open Lexical

/-- From *every* ECMA-404 scan, construct a grammar-level ECMAScript
scan of ParseJSON's parenthesized script. Every consumed input element
is maximal. This first witness uses the division goal throughout the
suffix. Contexts.lean then constructs the syntactically required goals
and proves they recognize the same input elements. -/
theorem tokenize_wrapped {choice : NumericText.Choice} {s : JSString} {ts : JSONText.Tokens}
    (scan : JSONText.Scan choice s.val ts) :
    ∃ (goals : List (Bool × Bool)) (tokens : Stream) (lp rp semi : Token),
      Correspond {} ts tokens ∧ lp.text.map Fin.val = [40] ∧ rp.text.map Fin.val = [41] ∧
      semi.text.map Fin.val = [59] ∧
      tokenizes {} goals (Script.wrapped s) (lp :: (tokens ++ [rp,semi])) := by
  obtain ⟨tokens,rp,semi,align,right,last,trail⟩ := suffix scan []
  obtain ⟨gs,next⟩ := trail.scan
  have left : Emitted true [40] (UTF16.stringToCodePoints s ++ [41,59]) :=
    mark (i := 1) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) true
  exact ⟨(false,false)::gs,tokens,tok [] [40],rp,semi,align,rfl,right,last,
    .emit left.1 left.2 next⟩

/-- A successful parse in the ECMA-404 implementation always admits a
real lexical and syntactic ECMAScript derivation on the original source,
with the supplemental ParenthesizedExpression derivation on its span. -/
theorem script_derivation (ok : Parser.document choice s = some tree) :
    ∃ (w : Script.Witness s) (lp rp semi : Token) (tokens : Stream),
      w.tokens = lp :: (tokens ++ [rp,semi]) ∧
      ∀ env, Nonempty (Parse w.config .ParenthesizedExpression (arrowArgs env)
        (lp :: (tokens ++ [rp]))) := by
  obtain ⟨ts,scan,expr⟩ := (JSONText.document_tree _ _ _).mp ok
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,full⟩ := tokenize_wrapped (s := s) scan
  obtain ⟨parse⟩ := wrapped expr align left right last
  exact ⟨⟨{},rfl,gs,_,full,parse⟩,lp,rp,semi,tokens,rfl,supplemental expr align left right⟩

theorem witness (ok : Parser.document choice s = some tree) : Nonempty (Script.Witness s) :=
  let ⟨w,_⟩ := script_derivation ok
  ⟨w⟩

end Ecma262.Grammar.JSONScript
