module

public import Ecma262.Grammar.JSONScript.Refined
public import Ecma262.Runtime.IdentifierReference.Long

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LabelAudit.Long
open Grammar JSONScript JSONScript.Lexical Grammar.ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The labelled empty statement f$$...$:; for arbitrary label lengths.
The first character selects a common-token lexical goal. -/
def suffix (n : Nat) : Source := List.replicate n 36
def letters (n : Nat) : Source := 102 :: suffix n
def source (n : Nat) : Source := letters n ++ [58,59]
def name (n : Nat) : Token := ⟨letters n,false,[]⟩
def colon : Token := ⟨[58],false,[]⟩
def endMark : Token := ⟨[59],false,[]⟩
def tokens (n : Nat) : Grammar.Stream := [name n,colon,endMark]

theorem width (n : Nat) : ((letters n).flatMap UTF16.encode).length = n+1 := by
  have size : ((suffix n).flatMap UTF16.encode).length = n := by
    unfold suffix
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.flatMap_cons,List.length_append,ih,Nat.add_comm];rfl
  rw [letters,List.flatMap_cons,List.length_append,size,Nat.add_comm];rfl

private def start : Build {} .IdentifierName (input [102]) :=
  .chain (.head _) (.chain (.head _) (.chain (.head _) ⟨_,.head _,fun _ _ => .char rfl .done⟩))

private def part : Build {} .IdentifierPart (input [36]) :=
  .chain (.head _) ⟨_,.tail _ (.head _),fun _ _ => .chars rfl .done⟩

theorem append_input (n : Nat) (tail : Grammar.Stream) :
    input (letters n) ++ (input [36] ++ tail) = input (letters (n+1)) ++ tail := by
  have eq : letters (n+1) = letters n ++ [36] := by
    simp only [letters,suffix,List.replicate_succ',List.cons_append]
  simp only [eq,input,List.map_append,List.append_assoc]

private theorem cast_forest {env body ts ts' rest}
    (d : Derivation {} (productions {}) env body ts rest) (eq : ts = ts') :
    (eq ▸ d : Derivation {} (productions {}) env body ts' rest).forest = d.forest := by
  cases eq
  rfl

def build : (n : Nat) → Build {} .IdentifierName (input (letters n))
  | 0 => start
  | n+1 =>
    ⟨_,.tail _ (.head _),fun env tail => (append_input n tail) ▸
      ((build n).call (ρ := env) (args := []) (part.call (tail := tail) (args := []) .done))⟩

theorem lexeme (n : Nat) (env : Env) (tail : Grammar.Stream) :
    identifierCodePoints ((build n).node env tail) = some (letters n) ∧
    fullyRefined ((build n).node env tail) = true := by
  induction n generalizing env tail with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [build]
    unfold Build.node
    simp only [cast_forest,Build.call_forest,Derivation.forest]
    let prior := (build n).node (bindArgs {} env []) (input [36] ++ tail)
    have read : identifierCodePoints prior = some (letters n) := (ih _ _).1
    have done : fullyRefined prior = true := (ih _ _).2
    change (do return (← [identifierCodePoints prior,some ([36] : Source)].mapM id).flatten :
      Option Source) = _ ∧ (true && ((fullyRefined prior) && true)) = true
    rw [read,done]
    simp [letters,suffix,List.replicate_succ']

theorem emitted (n : Nat) : Emitted true (letters n) [58,59] := by
  have idLex : lexical {} .IdentifierName (source n) [58,59] := by
    unfold lexical source
    rw [show input (letters n ++ [58,59]) = input (letters n) ++ input [58,59] from List.map_append]
    exact ⟨(build n).call .done⟩
  have commonLex := derive (nt := .CommonToken) (body := [.call .IdentifierName []])
      (chunk := letters n) (rest := [58,59]) (.head _) idLex
  have first : (102 : CodePoint).val ∈ starts := by decide
  refine ⟨⟨rfl,by simp [letters],common true commonLex,?_,?_⟩,keep (p := 102) (by decide),
    ⟨_,_,rfl,first⟩⟩
  · intro other lex
    apply Keyword.maximal (letters n) [58,59] _ ⟨58,[59],rfl,by decide⟩ other
      (project true first lex)
    simp only [letters,suffix,List.all_cons,Bool.and_eq_true,List.all_eq_true,List.mem_replicate]
    exact ⟨⟨rfl,rfl⟩,fun _ h => by cases h.2; exact ⟨rfl,rfl⟩⟩
  · intro _
    exact after_sep ⟨58,[59],rfl,by decide⟩

theorem scanned (n : Nat) :
    ∃ gs, Lexed {} .Script [] [] true [] gs (source n) (tokens n)
      (List.replicate (tokens n).length false) := by
  have delim : Emitted false [58] [59] :=
    mark (i := 36) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  have finish : Emitted false [59] [] :=
    mark (i := 7) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  have trail : Trail [] [58,59] [colon,endMark] := .emit delim (.emit finish .done)
  have clean : Clean [name n] := by
    intro t mem
    cases List.mem_singleton.mp mem
    exact (emitted n).starter
  obtain ⟨gs,next⟩ := trail.lexed clean
  refine ⟨(false,false)::gs,?_⟩
  exact .emit (inserted := false) (.inl rfl) (by intro h; contradiction)
    (emitted n).longest (emitted n).token next

def program (n : Nat) (large : 10 < n+1) : Parse {} .Script [] (tokens n) := by
  refine Derivation.call (part := tokens n) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 3 refine Derivation.call (part := tokens n) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens n) (ts := [])
    (r := ⟨[],[.call .LabelledStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by iterate 10 apply List.Mem.tail
        exact .head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens n) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [name n]) (ts := [colon,endMark]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · refine Derivation.call (part := [name n]) (ts := [colon,endMark])
      (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp)
      (.token (Build.lexical ((build n).parse []) _) .done) ?_ .done
    have ok := (IdentifierReference.not_reserved ((name n).text.map Fin.val)
      (by simpa [name,letters,suffix])).1
    simp [Condition.holds,spelling,ok]
  · refine Derivation.call (part := [endMark]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [endMark]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    exact Derivation.call (part := [endMark]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl .done) rfl .done

def env : Env := fun _ => false
def pass (ρ : Env) := bindArgs {} ρ [.pass .Yield,.pass .Await,.pass .Return]
def base := bindArgs {} env [.off .Yield,.off .Await,.off .Return]
def outer := pass (pass (pass base))
def item := Node.production .LabelledItem [endMark] (pass outer) [
  .production .Statement [endMark] (pass (pass outer)) [.production .EmptyStatement [endMark] env [.terminal [endMark]]]]
def identifier (n : Nat) (nodes : List Node) := Node.production .LabelIdentifier [name n] (bindArgs {} outer [.pass .Yield,.pass .Await]) [
  .production .Identifier [name n] env [.token .IdentifierName (name n) nodes]]
def wrap (n : Nat) (idNode : Node) :=
  Node.production .Script (tokens n) env [
    .production .ScriptBody (tokens n) env [
      .production .StatementList (tokens n) base [
        .production .StatementListItem (tokens n) (pass base) [
          .production .Statement (tokens n) (pass (pass base)) [
            .production .LabelledStatement (tokens n) outer [idNode,.terminal [colon],item]]]]]]
def label (n : Nat) := identifier n [root ((build n).parse [])]
def tree (n : Nat) := wrap n (label n)

theorem root_eq (n : Nat) (large : 10 < n+1) : root (program n large) = tree n := by
  change wrap n (identifier n (Build.lexical ((build n).parse []) env).forest) = _
  rw [Build.lexical_forest]
  rfl

theorem ready (n : Nat) : fullyRefined (tree n) = true := by
  let child := root ((build n).parse [])
  have done : fullyRefined child = true := by
    unfold child
    rw [Build.root_parse]
    exact (lexeme _ _ _).2
  change fullyRefined (wrap n (identifier n [child])) = true
  let one := fun (x : Bool) => true && (x && true)
  change one (one (one (one (one (true && (one (one (one (fullyRefined child))) &&
    (true && (true && true)))))))) = true
  rw [done]
  rfl

theorem parsed (n : Nat) (large : 10 < n+1) :
    RefinedText {} .Script [] (source n) (tree n) := by
  let parse := program n large
  have steps : Steps {} .Script [] [] (tokens n) (tokens n)
      (List.replicate (tokens n).length false) (roles .other parse) := by
    apply Lexical.copy (by simp [Plain]) _ (by simpa using roles_count parse .other)
    simp only [tokens,plain_cons]
    exact ⟨rfl,rfl,rfl,fun _ h => nomatch h⟩
  obtain ⟨gs,lexed⟩ := scanned n
  apply refined_text lexed steps
  rw [show root parse = tree n from root_eq n large]
  exact ⟨.unchanged,ready n⟩

end Ecma262.Runtime.LabelAudit.Long
