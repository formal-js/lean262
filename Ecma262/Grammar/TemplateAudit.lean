module

public import Ecma262.Grammar.TemplateAudit.Scanner

@[expose] public section

namespace Ecma262.Grammar.TemplateAudit
open Runtime.SourceAgreement.Localization
open Lexical Numerals Quoted
open StringNumeric (point tokens Base)
open Template

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Config} {k : NT} {ds rest : List Nat} {xs : List Node}

variable {source chunk after : Source} {g : Goal} {tail : Bool} {kind : Kind}

/-- Exact token recognition at both template openings. Backticks can
start a template in all five input goals. A right brace continues a
template only in the two goals admitting TemplateSubstitutionTail. -/
theorem scanner_iff (ok : allows g tail = true) :
    Longest c g (opening tail :: source) chunk after ↔
      opening tail :: source = chunk ++ after ∧
        ∃ k : Kind, k.isTail = tail ∧ Nonempty (Parse c k.nt [] (input chunk)) := by
  constructor
  · intro step
    obtain ⟨k,a,_,same,eq,h⟩ := project ok step.recognized
    cases List.append_cancel_right (eq.symm.trans step.parts)
    obtain ⟨p,_⟩ := hit_parse h
    exact ⟨step.parts,k,same,⟨p⟩⟩
  · rintro ⟨eq,k,rfl,⟨p⟩⟩
    obtain ⟨_,h,_⟩ := parse_hit (kind := k) p after
    rw [eq]
    exact (longest ok h).1

theorem emit (p : Parse c kind.nt [] (input chunk))
    (ok : allows (chooseGoal first regexp tails) kind.isTail = true)
    (more : Scan c false [] scans after tokensOut) (pending : Source) :
    Scan c first pending ((regexp,tails)::scans) (chunk ++ after)
      (⟨chunk,containsLT pending,pending⟩ :: tokensOut) := by
  obtain ⟨_,h,_⟩ := parse_hit (kind := kind) p after
  obtain ⟨step,token⟩ := longest ok h
  exact .emit step token more

/-- Independent lexical derivations, even if read at different scanner
suffixes, agree on the exact forest and consumed token, including the
choice between a terminating backtick and an interpolation opener. -/
theorem unique {l r : Kind} {b : Source} (p : Parse c l.nt [] (input chunk))
    (q : Parse c r.nt [] (input b)) (same : chunk ++ after = b ++ source) :
    l = r ∧ chunk = b ∧ after = source ∧ root p = root q := by
  obtain ⟨_,a,x⟩ := parse_hit (kind := l) p after
  obtain ⟨_,d,y⟩ := parse_hit (kind := r) q source
  obtain ⟨rfl,parts,endEq,rfl⟩ := predict a d (by rw [←List.map_append,←List.map_append,same])
  have eq : chunk = b := (List.map_inj_right (fun _ _ => Fin.ext)).mp parts
  refine ⟨rfl,eq,(List.map_inj_right (fun _ _ => Fin.ext)).mp endEq,?_⟩
  rw [x,y,parts]

/-- `none` in the cooked projection has two different meanings. A
NotEscapeSequence gives the ECMAScript value undefined. A valid TV
outside the String domain has no value. TRV is checked independently. -/
def cook : Option Units → Option (Option JSString)
  | none => some none
  | some units => some <$> fromUnits units

def part (cooked : Option Units) (raw : Source) : Option TemplatePart := do
  let text ← fromUnits (raw.flatMap UTF16.encode)
  return ⟨← cook cooked,text⟩

theorem Component.agreement {node : Node} {payload : List Nat} {v : Option Units}
    (h : Component node payload v) :
    ∃ normalized, Lines (payload.map point) normalized ∧
      trv node = fromUnits (normalized.flatMap UTF16.encode) ∧
      tv node = (v >>= fromUnits) ∧ templateString node false = cook v ∧
      node.contains .NotEscapeSequence = v.isNone ∧ templatePart node = part v normalized := by
  obtain ⟨ps,lines,eq⟩ := h.raw_eq
  have cooked : templateString node false = cook v := by rw [h.cooked_eq]; cases v <;> rfl
  refine ⟨ps,lines,eq,h.tv_eq,cooked,h.invalid,?_⟩
  rw [templatePart,part,cooked,eq]

/-- From the lexical witness actually carried by a token, recover the
entire sequence of TemplateCharacters with original lookahead, under
any surrounding source suffix. The scanner goal, lexical component and
syntactic token agree on TV, TRV and the location of invalid escapes. -/
theorem agreement {t : Token} (p : Parse c kind.nt [] (input t.text)) (after : Source) :
    ∃ payload children v, t.text.map Fin.val = kind.first :: (payload ++ kind.last) ∧
      Sequence c payload (kind.last ++ after.map Fin.val) children v ∧
      Component (root p) payload v ∧
      Component (.token kind.nt t [root p]) payload v ∧
      ∃ q : Parse c kind.goal [] (input t.text), Component (root q) payload v := by
  obtain ⟨_,hit,tree⟩ := parse_hit (kind := kind) p after
  obtain ⟨payload,children,v,shape,_,chars,comp⟩ := TemplateAudit.component hit
  obtain ⟨q,built⟩ := wrap (kind := kind) p
  rw [tree]
  refine ⟨payload,children,v,shape,chars,comp,comp.token _,q,?_⟩
  rw [built,tree]
  have w := comp.chain
  rw [make,Numerals.spelling] at w
  exact w

/-- The token constructor of the syntactic grammar passes its inherited
environment into the lexical subderivation. Template components pass no
arguments and reset that environment. The actual token node, including
its original line and trivia fields, has exactly the scanner's TV/TRV. -/
theorem token {t : Token}
    (d : Derivation c (productions c) env [.call kind.nt []] (input t.text) [])
    (after : Source) :
    ∃ payload children v, t.text.map Fin.val = kind.first :: (payload ++ kind.last) ∧
      Sequence c payload (kind.last ++ after.map Fin.val) children v ∧
      Component (.token kind.nt t d.forest) payload v := by
  have witness {ts : Stream} (q : Derivation c (productions c) env [.call kind.nt []] ts []) :
      ∃ p : Parse c kind.nt [] ts, q.forest = [root p] := by
    cases q with
    | @call _ _ _ _ part _ _ _ m en sub ck next =>
      cases next
      exact ⟨.call (part := part) (ts := []) m en sub ck .done,
        by simp [Derivation.forest,root];rfl⟩
  obtain ⟨p,tree⟩ := witness d
  obtain ⟨payload,children,v,shape,chars,_,comp,_⟩ := agreement (kind := kind) (t := t) p after
  rw [tree]
  exact ⟨payload,children,v,shape,chars,comp⟩

end Ecma262.Grammar.TemplateAudit
