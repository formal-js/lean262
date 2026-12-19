module

public import Ecma262.Grammar.JSONScript.Refined

@[expose] public section

namespace Ecma262.Runtime.SourceBounds
open Grammar Grammar.ASI Grammar.JSONScript Grammar.JSONScript.Lexical
open Grammar.JSONScript.Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

/-- The source is an array-expression statement whose only element is
a literal with exactly n ordinary ASCII characters. Neither source nor
the unbounded sequence of decoded units requires a String value. -/
def letters (n : Nat) : Units := List.replicate n 97
def tailUnits (n : Nat) : Units := letters n ++ [34]
def quoted (n : Nat) : Source := Quoted.points (34 :: tailUnits n)
def source (n : Nat) : Source := 91 :: (quoted n ++ [93,59])
def value (n : Nat) := tok [] (quoted n)
def left := tok [] [91]
def right := tok [] [93]
def tokens (n : Nat) : Stream := [left,value n,right,semi]

theorem plainBody (n : Nat) : JSONText.Body (tailUnits n) (letters n) := by
  unfold tailUnits letters
  induction n with
  | zero => exact .close
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact .plain (by decide) ih

theorem spelled (n : Nat) : quoted n = 34 :: Quoted.points (tailUnits n) :=
  Quoted.points_ascii 34 _ (by decide)

theorem emitted (n : Nat) (rest : Source) : Emitted false (quoted n) rest := by
  obtain ⟨_,recognized,maximal⟩ := string_token (plainBody n) rest
  change lexical {} .StringLiteral (quoted n ++ rest) rest at recognized
  change ∀ other, lexical {} .StringLiteral (quoted n ++ rest) other →
    rest.length ≤ other.length at maximal
  rw [spelled] at recognized maximal ⊢
  exact emit_literal (p := 34) (nt := .StringLiteral) (by decide) rfl
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) recognized maximal (by intro h; contradiction)

theorem scanned (n : Nat) :
    ∃ gs, Lexed {} .Script [] [] true [] gs (source n) (tokens n)
      (List.replicate (tokens n).length false) := by
  have first : Emitted true [91] (quoted n ++ [93,59]) :=
    mark (i := 3) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) true
  have close : Emitted false [93] [59] :=
    mark (i := 4) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  have endMark : Emitted false [59] [] :=
    mark (i := 7) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  have trail : Trail [] (quoted n ++ [93,59]) [value n,right,semi] :=
    .emit (emitted n _) (.emit close (.emit endMark .done))
  have clean : Clean [left] := by
    intro t mem
    cases List.mem_singleton.mp mem
    exact first.starter
  obtain ⟨gs,next⟩ := trail.lexed clean
  refine ⟨(false,false)::gs,?_⟩
  exact .emit (inserted := false) (.inl rfl) (by intro h; contradiction)
    first.longest first.token next

abbrev Quotation (n : Nat) := Parse {} .StringLiteral [] (input (quoted n))

variable {n : Nat}

def element (p : Quotation n) : Build {} .AssignmentExpression [value n] :=
  (Build.token (value n) (.tail _ (.tail _ (.tail _ (.head _)))) p).literal.assignment

def array (p : Quotation n) : Build {} .Expression [left,value n,right] :=
  (Build.array (l := left) (r := right) rfl rfl (element p).first).asArray.expression

def statement (p : Quotation n) : Build {} .ExpressionStatement (tokens n) :=
  ⟨_,.head _,fun _ tail => .look rfl ((array p).call (tail := semi::tail) (.word rfl .done))⟩

def program (p : Quotation n) := (statement p).script
def tree (p : Quotation n) := root ((program p).parse [])

theorem certificate (p : Quotation n) : Certificate (tree p) := by
  unfold tree
  rw [Build.root_parse]
  have item : Complete (element p) := Complete.direct rfl
  have expr : Complete (array p) :=
    Complete.chain (by intros; constructor; certify_json_local; rfl)
      (Complete.asArray (Complete.array (Complete.first item)))
  have stmt : Complete (statement p) := by
    intro ρ tail
    exact Certificate.lift (by certify_json_local)
      (cons (expr _ _) (cons (.terminal _) (by simp [Ready,Derivation.forest]))) rfl
  unfold program Build.script
  simp only [Build.node,Build.chain,Derivation.forest,Build.call_forest]
  iterate 5
    refine Certificate.lift (by certify_json_local) ?_ rfl
    refine cons ?_ (by simp [Ready])
  exact stmt _ _

theorem parsed (p : Quotation n) : RefinedText {} .Script [] (source n) (tree p) := by
  let parse := (program p).parse []
  have steps : Steps {} .Script [] [] (tokens n) (tokens n)
      (List.replicate (tokens n).length false) (roles .other parse) := by
    apply Lexical.copy (by simp [Plain]) _ (by simpa using roles_count parse .other)
    simp only [tokens,plain_cons]
    exact ⟨by decide,by rw [show (value n).text = quoted n from rfl,spelled]; rfl,
      by decide,by decide,fun _ h => nomatch h⟩
  obtain ⟨gs,lexed⟩ := scanned n
  exact refined_text lexed steps (.mk .unchanged (certificate p).refined)

end Ecma262.Runtime.SourceBounds
