module

public import Ecma262.Runtime.JSONAgreement.Script
public import Ecma262.Runtime.JSONScriptEvaluation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAgreement
open Grammar JSONScript JSON ASI

set_option maxRecDepth 8192

variable {s : JSString} {choice : NumericText.Choice} {tree : Tree}
  {ts : Stream} {x y : Node} {r : Realm}

theorem point {t : Token} {p : CodePoint} (h : t.text.map Fin.val = [p.val]) :
    t.text = [p] :=
  (List.map_inj_right (f := Fin.val) (fun _ _ => Fin.ext)).mp h

private theorem outside {t : Token} (non : excluded.contains nt)
    (parse : Nonempty (Parse {} nt [] (input t.text))) :
    t.text.map Fin.val ≠ [40] ∧ t.text.map Fin.val ≠ [41] := by
  obtain ⟨d⟩ := parse
  have impossible {p : CodePoint} (cert : ParseFailure.Closed {} excluded p)
      (eq : t.text.map Fin.val = [p.val]) : False := by
    rw [point eq] at d
    exact ParseFailure.Closed.noStart cert d non (t := ⟨[p],false,[]⟩)
      (tail := []) (suffix := []) rfl rfl
  exact ⟨impossible (p := 40) rfl,impossible (p := 41) rfl⟩

private theorem piece (h : Piece {} atom ts) : Interior ts := by
  cases h with
  | null _ parse | boolean _ parse | string _ _ parse | number _ parse =>
    intro t mem
    cases List.mem_singleton.mp mem
    exact outside (by decide) parse
  | negative sign _ _ parse =>
    intro t mem
    rcases List.mem_cons.mp mem with rfl|mem
    · rw [sign]; decide
    · cases List.mem_singleton.mp mem
      exact outside (by decide) parse
  | leftSquare eq | rightSquare eq | leftBrace eq | rightBrace eq | colon eq | comma eq =>
    intro t mem
    cases List.mem_singleton.mp mem
    rw [eq]
    decide

theorem inside (correspond : Correspond {} xs ts) : Interior ts := by
  induction correspond with
  | nil => simp [Interior]
  | cons part _ ih =>
    intro t mem
    exact (List.mem_append.mp mem).elim (piece part t) (ih t)

/-- The exact remaining expression obligation for one JSON text.
The supplied suffix contains only the right parenthesis, as in the
supplemental ParenthesizedExpression parse. No ASI, outer Script or
alternative tokenization hypotheses are imposed on the expression. -/
def UniqueBody (choice : NumericText.Choice) (s : JSString) (tree : Tree) :=
  ∀ ⦃xs ts⦄ ⦃rp : Token⦄, JSONText.Scan choice s.val xs → JSONText.Expression xs tree →
    Correspond {} xs ts → Lexical.Clean ts → rp.text.map Fin.val = [41] →
    Determined .Expression inner ts [rp]

def Unique (s : JSString) :=
  ∀ ⦃x y⦄, RefinedText {} .Script [] (Script.wrapped s) x →
    RefinedText {} .Script [] (Script.wrapped s) y → x = y

theorem reduce (doc : Parser.document choice s = some tree) (det : UniqueBody choice s tree) :
    Unique s := by
  intro x y a b
  obtain ⟨xs,scan,expr⟩ := (JSONText.document_tree _ _ _).mp doc
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,lex,_,clean⟩ :=
    contextual_tokens_clean (s := s) scan
  obtain ⟨p⟩ := JSONScript.wrapped expr align left right last
  have steps := Lexical.written_steps align clean left right last p
  obtain ⟨q,_,u,ru,first⟩ := (LexicalDeterminism.fixed_stream rfl lex p steps).mp a
  obtain ⟨v,_,w,rw,second⟩ := (LexicalDeterminism.fixed_stream rfl lex p steps).mp b
  have equal (parse : Parse {} .Script [] (lp :: (tokens ++ [rp,semi]))) :
      ∃ d : Parse {} .Script [] ((lp :: (tokens ++ [rp])) ++ [semi]), root d = root parse := by
    have eq : ((lp :: (tokens ++ [rp])) ++ [semi]) = (lp :: (tokens ++ [rp,semi])) := by simp
    rw [eq]
    exact ⟨parse,rfl⟩
  obtain ⟨d,hd⟩ := equal q
  obtain ⟨e,he⟩ := equal v
  rw [←hd] at ru
  rw [←he] at rw
  have agreement := unique_script (point left) right (inside align)
    (det scan expr align clean right) d e ru rw
  rw [←first,←second,agreement]

/-- For this input, evaluation through *any* fully refined script
agrees with the runtime, even for duplicate keys or a reviver. -/
theorem Unique.derived (det : Unique s) (doc : Parser.document r.options.roundUp s = some tree)
    (parsed : RefinedText {} .Script [] (Script.wrapped s) x) :
    Script.Derived r s x tree := by
  obtain ⟨_,_,_,_,_,d,_⟩ := Script.derive r s ((JSONText.exact _ _).mp ⟨_,doc⟩)
  cases det d.parsed parsed
  cases Option.some.inj (d.doc.symm.trans doc)
  exact d

theorem Unique.parse (det : Unique s) (doc : Parser.document r.options.roundUp s = some tree)
    (parsed : RefinedText {} .Script [] (Script.wrapped s) x) (reviver : Value) :
    JSON.parse r (.string s) reviver = Script.parseFromScript r x reviver :=
  (det.derived doc parsed).parse reviver

end Ecma262.Runtime.JSONAgreement
