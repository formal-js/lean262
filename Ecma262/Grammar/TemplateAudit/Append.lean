module

public import Ecma262.Grammar.TemplateAudit.Component

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TemplateAudit
open Runtime.SourceAgreement.Localization
open Lexical Numerals Quoted
open StringNumeric (point tokens Base)
open Template

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Config} {k : NT} {ds rest : List Nat} {xs : List Node}

/-- Every lexical lookahead inside a component sees at most the next
code point. The delimiter therefore shields all lookaheads from changes
to the code after the template component. -/
private def interior : NT → Bool
  | .TemplateCharacters | .TemplateCharacter | .TemplateEscapeSequence
  | .NotEscapeSequence | .NotCodePoint | .CodePoint | .DecimalDigit
  | .CharacterEscapeSequence | .HexEscapeSequence | .UnicodeEscapeSequence
  | .SingleEscapeCharacter | .NonEscapeCharacter | .SourceCharacter
  | .LineTerminatorSequence | .LineContinuation | .HexDigit | .Hex4Digits
  | .HexDigits | .NumericLiteralSeparator => true
  | _ => false

private def single : Atom → Bool
  | .call nt _ => interior nt
  | .opt a => single a
  | .chars _ | .char _ | .look _ [[.word _]] => true
  | _ => false

private theorem closure (nt : NT) (c : Config) :
    (!interior nt || (productions c nt).all fun r => r.rhs.all single) = true := by
  cases nt <;> rfl

private theorem sameHead {ts endPos new : Stream}
    (p : Derivation c (productions c) ρ rhs ts endPos) (same : endPos.head? = new.head?) :
    ts.head? = (p.forest.flatMap Node.span ++ new).head? := by
  conv => lhs; rw [← p.forest_span]
  cases p.forest.flatMap Node.span <;> first | rfl | exact same

private theorem safeLook {ts alt : Stream} (ok : single (.look b alts))
    (checked : alts.any (fun a => ahead a ts) = b) (same : ts.head? = alt.head?) :
    alts.any (fun a => ahead a alt) = b := by
  have shape : ∃ codes, alts = [[Look.word codes]] := by
    cases alts with
    | nil => contradiction
    | cons a as =>
      cases a with
      | nil => contradiction
      | cons head tail =>
        cases head <;> cases tail <;> cases as <;> first | contradiction | exact ⟨_,rfl⟩
  obtain ⟨_,rfl⟩ := shape
  cases ts <;> cases alt <;> simp only [List.head?_cons,List.head?_nil,Option.some.injEq,reduceCtorEq] at same
  all_goals first | contradiction | exact checked | cases same;exact checked

private def Gives (c : Config) (env : Env) (body : List Atom) (ts endPos : Stream)
    (xs : List Node) := ∃ q : Derivation c (productions c) env body ts endPos, q.forest = xs

private theorem rebase (d : Derivation c (productions c) env body ts endPos)
    (ok : body.all single) {new : Stream} (same : endPos.head? = new.head?) :
    Gives c env body (d.forest.flatMap Node.span ++ new) new d.forest := by
  induction d generalizing new with
  | done => exact ⟨.done,rfl⟩
  | chars h _ ih =>
    obtain ⟨next,eq⟩ := ih (Bool.and_eq_true_iff.mp ok).2 same
    simp only [Derivation.forest,List.flatMap_cons,Node.span,List.append_assoc]
    exact ⟨.chars h next,congrArg (_ :: ·) eq⟩
  | char h _ ih =>
    obtain ⟨next,eq⟩ := ih (Bool.and_eq_true_iff.mp ok).2 same
    exact ⟨.char h next,congrArg (_ :: ·) eq⟩
  | word | noLT | token => simp [single] at ok
  | look h next ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨q,eq⟩ := ih b same
    exact ⟨.look (safeLook a h (sameHead next same)) q,eq⟩
  | skip _ ih =>
    obtain ⟨q,eq⟩ := ih (Bool.and_eq_true_iff.mp ok).2 same
    exact ⟨.skip q,eq⟩
  | take _ ih =>
    obtain ⟨q,eq⟩ := ih ok same
    exact ⟨.take q,eq⟩
  | @call nt r _ _ part ts _ _ m en sub0 ck more ih tail =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    change interior nt = true at a
    have closed := closure nt c
    rw [a] at closed
    have ext := ih (List.all_eq_true.mp closed _ m) (sameHead more same)
    rw [show sub0.forest.flatMap Node.span = part from List.append_cancel_right sub0.forest_span] at ext
    obtain ⟨sub,eq⟩ := ext
    obtain ⟨q,same⟩ := tail b same
    simp only [Derivation.forest,List.flatMap_cons,Node.span,List.append_assoc]
    exact ⟨.call m en sub ck q,by simp only [Derivation.forest,same,eq]⟩

/-- Run a component's complete lexical derivation against another
stream, retaining the exact character forest and all suffix tests. -/
private theorem rebaseRow {before : Nat} {after : List Nat} (delimiter : after ≠ [])
    (d : Derivation c (productions c) env (between before after .TemplateCharacters) ts endPos)
    (extra : Stream) :
    Gives c env (between before after .TemplateCharacters) (d.forest.flatMap Node.span ++ extra) extra d.forest := by
  cases d with
  | chars left next =>
    cases next with
    | skip last =>
      cases last with
      | chars right done =>
        cases done
        simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil,List.append_assoc]
        exact ⟨.chars left (.skip (.chars right .done)),rfl⟩
    | take body =>
      cases body with
      | @call _ _ _ _ part _ _ _ m en sub ck last =>
        cases last with
        | @chars _ _ _ _ _ ps right done =>
          cases done
          have same : (input ps ++ endPos).head? = (input ps ++ extra).head? := by
            cases ps with
            | nil => exact (delimiter right.symm).elim
            | cons => rfl
          have good := closure .TemplateCharacters c
          have ext := rebase sub (List.all_eq_true.mp good _ m) same
          rw [show sub.forest.flatMap Node.span = part from List.append_cancel_right sub.forest_span] at ext
          obtain ⟨q,eq⟩ := ext
          simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil,List.append_assoc]
          exact ⟨.chars left (.take (.call m en q ck (.chars right .done))),by
            simp only [Derivation.forest,eq]⟩

/-- A token validated by the syntax grammar is recognized at any
scanner suffix with the same lexical children. In particular, incomplete
escapes cannot read through either type of closing delimiter. -/
theorem parse_hit {kind : Kind} {source : Source} (p : Parse c kind.nt [] (input source))
    (after : Source) : ∃ xs, Hit c kind.nt (source.map Fin.val) (after.map Fin.val) xs ∧
      root p = make kind.nt clear (source.map Fin.val) xs := by
  have initial : Match c [.call kind.nt []] (source.map Fin.val) [] p.forest := by
    refine ⟨source,[],rfl,rfl,?_⟩
    change Gives c clear [.call kind.nt []] (input source ++ []) [] p.forest
    rw [List.append_nil]
    exact ⟨p,rfl⟩
  obtain ⟨xs,eq,a,b,sa,sb,r,m,en,ck,d,tree⟩ := initial.only
  have same : a = source := (List.map_inj_right (fun _ _ => Fin.ext)).mp sa
  subst a
  simp only [List.map_eq_nil_iff] at sb
  subst b
  rw [Kind.grammar,List.mem_singleton] at m
  subst r
  have non : kind.last ≠ [] := by cases kind <;> decide
  have ext := rebaseRow non d (input after)
  have span : d.forest.flatMap Node.span = input source := List.append_cancel_right d.forest_span
  erw [span] at ext
  obtain ⟨q,found⟩ := ext
  refine ⟨xs,⟨source,after,rfl,rfl,⟨[],between kind.first kind.last .TemplateCharacters,.always⟩,by rw [Kind.grammar];exact .head _,en,ck,q,found.trans tree⟩,?_⟩
  have singleton {ts} (d : Parse c kind.nt [] ts) : d.forest = [root d] := by
    cases d with
    | call _ _ _ _ done => cases done; simp [Derivation.forest,root]
  rw [singleton p] at eq
  exact (List.cons.inj eq).1

theorem hit_lexical {a b : Source} (h : Hit c k (a.map Fin.val) (b.map Fin.val) xs) :
    lexical c k (a ++ b) b := by
  obtain ⟨u,v,p,q,r,m,en,ck,d,_⟩ := h
  have x : u = a := (List.map_inj_right (fun _ _ => Fin.ext)).mp p
  have y : v = b := (List.map_inj_right (fun _ _ => Fin.ext)).mp q
  subst u v
  unfold lexical
  rw [show input (a ++ b) = input a ++ input b from List.map_append]
  exact ⟨.call (part := input a) (ts := input b) m en d ck .done⟩

/-- Conversely, the parser can replay the exact scanner derivation
on the isolated token, dropping the external suffix. -/
theorem hit_parse {kind : Kind} {source : Source}
    (h : Hit c kind.nt (source.map Fin.val) rest xs) :
    ∃ p : Parse c kind.nt [] (input source), root p = make kind.nt clear (source.map Fin.val) xs := by
  obtain ⟨a,b,sa,_,r,m,en,ck,d,tree⟩ := h
  have same : a = source := (List.map_inj_right (fun _ _ => Fin.ext)).mp sa
  subst a
  rw [Kind.grammar,List.mem_singleton] at m
  subst r
  have non : kind.last ≠ [] := by cases kind <;> decide
  have ext := rebaseRow non d []
  have span : d.forest.flatMap Node.span = input source := List.append_cancel_right d.forest_span
  erw [span] at ext
  obtain ⟨q,found⟩ := ext
  have proof : Gives c clear [.call kind.nt []] (input source ++ []) []
      [make kind.nt clear (source.map Fin.val) xs] := by
    refine ⟨.call (r := ⟨[],between kind.first kind.last .TemplateCharacters,.always⟩)
      (part := input source) (ts := []) (by rw [Kind.grammar];exact .head _) en q ck .done,?_⟩
    change [Node.production kind.nt (input source) clear q.forest] = _
    rw [found.trans tree,make,Numerals.spelling]
  rw [List.append_nil] at proof
  obtain ⟨p,pieces⟩ := proof
  have singleton {ts} (d : Parse c kind.nt [] ts) : d.forest = [root d] := by
    cases d with
    | call _ _ _ _ done => cases done; simp [Derivation.forest,root]
  exact ⟨p,(List.cons.inj ((singleton p).symm.trans pieces)).1⟩

end Ecma262.Grammar.TemplateAudit
