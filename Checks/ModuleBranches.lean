import Ecma262.Runtime.ModuleCoverage.Branches
import Checks.ModuleSimple

namespace Checks.ModuleBranches
open Ecma262 Grammar Runtime Grammar.ASI Chart SourceCode
open Runtime.ModuleCoverage
open Checks.ModuleSyntax (cfg)
open Checks.ModuleExpressionSupport (letter snoc selfName ScannedAt spaceBefore finalToken)
open Checks.ModuleSimple (bareThis Item At asItem start)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ifToken : Token := ⟨[105,102],false,[]⟩
def elseToken : Token := ⟨[101,108,115,101],false,[]⟩
def lp : Token := ⟨[40],false,[32]⟩
def rp : Token := ⟨[41],false,[32]⟩
def prefixTokens := [ifToken,lp,bareThis,rp]
def innerTokens := prefixTokens ++ [semi,elseToken,finalToken]
def tokens := prefixTokens ++ innerTokens
def source := rawTokens tokens

private def Mark (p : CodePoint) := p = 40 ∨ p = 41 ∨ p = 59
private def blocked := ModuleExpressionSupport.excluded ++
  [.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,.PrivateIdentifier,
   .OptionalChainingPunctuator,.DivPunctuator]
private def short : List NT :=
  [.InputElementDiv,.CommonToken,.Punctuator,.OtherPunctuator,.RightBracePunctuator]
private def valid (p : CodePoint) : List Atom → Bool
  | .call n _ :: rest => rest.isEmpty && (short.contains n || blocked.contains n)
  | .chars text :: rest => rest.isEmpty && match text with
    | [] => false
    | x :: xs => x != p.val || xs.isEmpty
  | _ => false

variable {p : CodePoint} {xs : Source}

private theorem closed (m : Mark p) : ParseFailure.Closed cfg blocked p := by
  rcases m with rfl|rfl|rfl <;> rfl

private theorem short_rules (m : Mark p) :
    short.all (fun n => (productions cfg n).all fun r => valid p r.rhs) := by
  rcases m with rfl|rfl|rfl <;> rfl

private theorem single (d : Derivation cfg (productions cfg) ρ body src final)
    (m : Mark p) (ok : valid p body) (eq : src = input (p :: xs)) : final = input xs := by
  induction d with
  | @chars _ _ rest ts _ ps h next _ =>
    cases rest <;> try contradiction
    cases next
    cases ps with
    | nil => rw [← h] at ok; contradiction
    | cons x ys =>
      simp [input] at eq
      rw [← h] at ok
      simp [valid,eq.1] at ok
      subst ys
      exact eq.2
  | @call nt r env args part ts rest _ row enabled sub check next ih _ =>
    cases rest <;> try contradiction
    cases next
    change (short.contains nt || blocked.contains nt) = true at ok
    rcases Bool.or_eq_true_iff.mp ok with good|bad
    · exact ih (List.all_eq_true.mp (List.all_eq_true.mp (short_rules m) _
        (List.contains_iff_mem.mp good)) _ row) eq
    · exact False.elim (ParseFailure.Closed.noStart (closed m)
        (.call (part := part) (args := args) (ρ := env) row enabled sub check .done)
        bad (t := ⟨[p],false,[]⟩) (tail := input xs) eq rfl)
  | _ => contradiction

private theorem reading (m : Mark p) : Longest cfg .div (p::xs) [p] xs := by
  refine ⟨rfl,by simp,?_,?_,fun num => False.elim (ParseFailure.Closed.noLexical (closed m)
    (nt := .NumericLiteral) (by decide) num)⟩
  · refine ⟨Derivation.call (part := input [p]) (ts := input xs) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done⟩
    refine Derivation.call (part := input [p]) (ts := input xs) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [p]) (ts := input xs) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [p]) (ts := input xs)
      (r := ⟨[],[.chars [p.val]],.always⟩) ?_ (by simp)
      (.chars (ps := [p]) (ts := input xs) rfl .done) rfl .done
    rcases m with rfl|rfl|rfl <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail
  · rintro other ⟨d⟩
    have eq := congrArg List.length (single d m rfl (xs := xs) rfl)
    simp only [input,List.length_map] at eq
    exact Nat.le_of_eq eq.symm

private theorem mark (m : Mark p) {pending : Source} {before ts : Grammar.Stream}
    (after : ScannedAt (before ++ [⟨[p],containsLT pending,pending⟩]) false xs ts) :
    ∃ gs, Lexed cfg .Module [] before false pending gs (p::xs)
      (⟨[p],containsLT pending,pending⟩::ts) (false::List.replicate ts.length false) := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context cfg .Module [] before false
  have stable : StableGoal.stable (p::xs) := by rcases m with rfl|rfl|rfl <;> rfl
  have longest := StableGoal.longest (first := false) (r := false) (t := false) stable (reading m) r t
  obtain ⟨_,scan⟩ := after
  refine ⟨_,.emit (inserted := false) ctx (by intro;contradiction) longest ?_ scan⟩
  rintro (h|h|h|h|h)
  all_goals exact ParseFailure.Closed.noLexical (closed m) (nt := _) (by decide) h

private def headSource := rawTokens prefixTokens

private theorem headScan {initial : Bool} {before ts : Grammar.Stream} {rest : Source}
    (after : ScannedAt (before ++ prefixTokens) false rest ts) :
    ScannedAt before initial (headSource ++ rest) (prefixTokens ++ ts) := by
  refine ModuleExpressionSupport.next (pending := []) (p := 105) (ps := [102])
    (rest := 40 :: (bareThis.text ++ (32 :: 41 :: rest))) (snoc (letter 105 rfl) 102 rfl) rfl ?_
  refine spaceBefore (rest := 40 :: (bareThis.text ++ (32 :: 41 :: rest))) ?_
  refine mark (p := 40) (.inl rfl) (xs := bareThis.text ++ (32 :: 41 :: rest)) ?_
  refine ModuleExpressionSupport.next (pending := []) (p := 116) (ps := [104,105,115])
    (rest := 41 :: rest) selfName rfl ?_
  refine spaceBefore (rest := 41 :: rest) ?_
  refine mark (p := 41) (.inr (.inl rfl)) (xs := rest) ?_
  simp only [List.append_assoc,List.singleton_append]
  exact after

theorem scan : ScannedAt [] true source tokens := by
  refine headScan (rest := rawTokens innerTokens) ?_
  refine headScan (rest := 59 :: (elseToken.text ++ [32,59])) (ts := [semi,elseToken,finalToken]) ?_
  refine mark (p := 59) (pending := []) (.inr (.inr rfl)) (xs := elseToken.text ++ [32,59]) ?_
  refine ModuleExpressionSupport.next (pending := []) (p := 101) (ps := [108,115,101])
    (rest := [59]) (snoc (snoc (snoc (letter 101 rfl) 108 rfl) 115 rfl) 101 rfl) rfl ?_
  refine spaceBefore (rest := [59]) ?_
  refine mark (p := 59) (.inr (.inr rfl)) (xs := []) ?_
  exact ⟨[],.eof (.inl rfl)⟩

private def guard {rest out : Grammar.Stream} {body : List Atom} {env : Env}
    (tail : Derivation cfg (productions cfg) env body rest out) :
    Derivation cfg (productions cfg) env
      (.word [105,102] :: .word [40] :: .call .Expression [.on .In,.pass .Yield,.pass .Await] ::
        .word [41] :: body) (prefixTokens ++ rest) out := by
  refine .word (t := ifToken) rfl (.word (t := lp) rfl ?_)
  refine Derivation.call (part := [bareThis]) (ts := rp::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl tail)
  iterate 20
    refine Derivation.call (part := [bareThis]) (ts := rp::rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact .word rfl .done

private def empty (tok : Token) (h : tok.text.map Fin.val = [59])
    {rest out : Grammar.Stream} {body : List Atom} {env : Env}
    (tail : Derivation cfg (productions cfg) env body rest out) :
    Derivation cfg (productions cfg) env
      (.call .Statement [.pass .Yield,.pass .Await,.pass .Return] :: body)
      (tok :: rest) out := by
  refine Derivation.call (part := [tok]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl tail
  exact Derivation.call (part := [tok]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word h .done) rfl .done

/-- The ‘else’ belongs to the inner conditional. The lookahead at
the outer conditional is at EOF after both inner arms. -/
def parsed : Parse cfg .Module [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.take ?_) rfl .done
  iterate 2
    refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (guard (rest := innerTokens) ?_) rfl .done
  refine Derivation.call (part := innerTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl (.look rfl .done)
  refine Derivation.call (part := innerTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (guard (rest := [semi,elseToken,finalToken]) ?_) rfl .done
  exact empty semi rfl (.word (t := elseToken) rfl (empty finalToken rfl .done))

theorem text : RefinedText cfg .Module [] source (root parsed) := by
  obtain ⟨_,scanOK⟩ := scan
  refine .parsed scanOK parsed ?_ (⟨.unchanged,rfl⟩ : FullyRefines _ (root parsed) (root parsed))
  iterate 11 refine .copy (fun h => Bool.false_ne_true h.1) ?_
  exact .finish

theorem accepted : Accepted .module {} source (root parsed) := by
  refine ⟨text,rfl,rfl,SourceSuccess.pattern_coverage ?_⟩
  intro lit h
  change lit ∈ ([] : List Node) at h
  cases h

theorem covered : ∀ x ∈ ModuleBody.items (root parsed), Branches.supported x = true := by
  refine List.forall_mem_cons.mpr ⟨rfl,?_⟩
  exact fun _ m => (List.not_mem_nil m).elim

theorem support (r : Realm) :
    localSupport {r with browser := false} {} (root parsed) := by
  intro articles doc a i member
  have mem : a ∈ articles := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact Branches.ready accepted doc member (Operands.supply accepted rfl)
    (covered _ (doc.items.symm ▸ List.mem_map_of_mem mem))

def branch : ScriptBody :=
  let leaf := StatementAudit.plain .empty
  let inner := (ScriptBody.list [leaf,leaf]).nested (.ifElse .this leaf.code leaf.code)
  inner.nested (.ifThen .this inner.code)

theorem translated (r : Realm) :
    let realm := {r with browser := false}
    ModuleBody.compile realm (root parsed) {} = .ok (ExportAudit.assembleCode realm {} [branch]) := by rfl

end Checks.ModuleBranches
