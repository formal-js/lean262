import Ecma262.Runtime.SourceTranslation
import Ecma262.Grammar.JSONScript.Refined
import Checks.Refinement
import Checks.Modules

namespace Checks.SourceTranslation
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.SourceTranslation
open ASI JSONScript.Lexical
open JSONScript (Build)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem inserted_semicolon (r : Realm) (opts : ScriptSyntax.Options) :
    ∃ n body, RefinedText {} .Script [] Checks.ASI.debuggerToken.text n ∧
      ScriptSyntax.translatedScript {r with browser := false} opts {} n = .ok body := by
  have text := Checks.Refinement.source_refined
  obtain ⟨body,translated⟩ := script {r with browser := false} opts text
    (.body (.first .debugger))
  exact ⟨_,body,text,translated⟩

theorem empty_module (r : Realm) (opts : ScriptSyntax.Options) :
    ∃ code, ModuleBody.compile r (Modules.emptyTree r) opts = .ok code :=
  SourceTranslation.module r opts (Modules.parsed r) .empty

namespace Sequence

/-- Scripts consisting of a semicolon followed by any number of
`false,false ;` statements. Whitespace keeps the two kinds of terminal
spans distinct and the scanner must separate the comma from the word. -/
def word : Source := [102,97,108,115,101]
def f : Token := tok [] word
def comma : Token := tok [] [44]
def last : Token := tok [32] [59]
def chunk := [f,comma,f,last]
def bytes : Source := word ++ [44] ++ word ++ [32,59]

def tokens : Nat → Stream
  | 0 => []
  | n+1 => tokens n ++ chunk

def source : Nat → Source
  | 0 => []
  | n+1 => source n ++ bytes

theorem keyword (sep : Separated rest) : Emitted false word rest := by
  obtain ⟨_,h,max⟩ := JSONScript.false_token rest sep
  exact emit_literal (p := 102) (ps := [97,108,115,101]) (nt := .IdentifierName)
    (by decide) rfl (.head _) h max (fun _ => sep)

theorem follow (trail : Trail [] rest later) :
    Trail [] (bytes ++ rest) (chunk ++ later) := by
  have endMark : Emitted false [59] rest :=
    mark (i := 7) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  obtain ⟨step,skip⟩ := whitespace (p := 32) (by decide) (59::rest)
  have endTrail : Trail [] (32 :: 59 :: rest) (last :: later) :=
    .discard (chunk := [32]) (rest := 59::rest) ⟨_,_,rfl,by decide⟩ step skip
      (.emit endMark trail)
  have commaMark : Emitted false [44] (word ++ 32::59::rest) :=
    mark (i := 8) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) false
  exact .emit (keyword (rest := 44::(word ++ 32::59::rest)) ⟨44,_,rfl,by decide⟩)
    (.emit commaMark (.emit (keyword (rest := 32::59::rest) ⟨32,_,rfl,by decide⟩) endTrail))

theorem repeated (n : Nat) (trail : Trail [] rest later) :
    Trail [] (source n ++ rest) (tokens n ++ later) := by
  induction n generalizing rest later with
  | zero => exact trail
  | succ n ih =>
    rw [source,tokens,List.append_assoc,List.append_assoc]
    exact ih (follow trail)

theorem scanned (n : Nat) :
    ∃ gs, Lexed {} .Script [] [] true [] gs (59::source n) (semi :: tokens n)
      (List.replicate (semi :: tokens n).length false) := by
  have trail : Trail [] (source n) (tokens n) := by
    simpa using repeated n .done
  have first : Emitted true [59] (source n) :=
    mark (i := 7) (by decide) rfl (by decide) (by decide) (by intro h; contradiction) true
  have clean : Clean [semi] := by
    intro t mem
    cases List.mem_singleton.mp mem
    exact first.starter
  obtain ⟨gs,next⟩ := trail.lexed clean
  refine ⟨(false,false)::gs,?_⟩
  rw [List.length_cons,List.replicate_succ]
  exact .emit (inserted := false) (.inl rfl) (by intro h; contradiction)
    first.longest first.token next

def literal : Build {} .AssignmentExpression [f] := by
  apply Build.assignment
  apply Build.literal
  refine Build.token f (.tail _ (.head _)) ?_
  exact Derivation.call (part := input word) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := word) (ts := []) rfl .done) rfl .done

def pair : Build {} .Expression [f,comma,f] := by
  refine ⟨_,.tail _ (.head _),?_⟩
  intro ρ tail
  let left : Build {} .Expression [f] := .chain (.head _) literal
  exact left.call (tail := comma :: f :: tail) (.word rfl (literal.call (tail := tail) .done))

def item : Build {} .StatementListItem chunk := by
  refine .chain (.head _) ?_
  refine .chain (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine ⟨_,.head _,?_⟩
  intro ρ tail
  exact .look rfl (pair.call (tail := last :: tail) (.word rfl .done))

def leading : Build {} .StatementList [semi] := by
  iterate 2 refine .chain (.head _) ?_
  refine .chain (.tail _ (.tail _ (.head _))) ?_
  exact ⟨_,.head _,fun _ _ => .word rfl .done⟩

def statements : (n : Nat) → Build {} .StatementList (semi :: tokens n)
  | 0 => leading
  | n+1 => ⟨_,.tail _ (.head _),by
      intro ρ tail
      rw [tokens,List.cons_append,List.append_assoc]
      exact (statements n).call (tail := chunk ++ tail) (item.call (tail := tail) .done)⟩

def program (n : Nat) : Build {} .Script (semi :: tokens n) :=
  ⟨_,.head _,fun _ _ => .take ((Build.chain (nt := .ScriptBody) (.head _) (statements n)).call .done)⟩


theorem literal_shape (ρ : Env) (tail : Stream) : Expression (literal.node ρ tail) := by
  iterate 21 apply Expression.chain (by decide)
  exact .boolean

theorem pair_shape (ρ : Env) (tail : Stream) : Expression (pair.node ρ tail) := by
  apply Expression.binary (by decide)
  · exact .chain (by decide) (literal_shape _ _)
  · exact literal_shape _ _

theorem item_shape (ρ : Env) (tail : Stream) : Item (item.node ρ tail) :=
  .expression (pair_shape _ _)

theorem statements_shape (n : Nat) (ρ : Env) (tail : Stream) :
    Items ((statements n).node ρ tail) ∧ fullyRefined ((statements n).node ρ tail) = true := by
  induction n generalizing ρ tail with
  | zero => exact ⟨.first .empty,rfl⟩
  | succ n ih =>
    simp only [Build.node,statements]
    rw [JSONScript.Projection.forest_mpr (by simp [tokens]),
        JSONScript.Projection.forest_mpr (by simp),
        JSONScript.Projection.forest_mpr (by simp)]
    simp only [Build.call_forest,Derivation.forest]
    refine ⟨.more (ih _ _).1 (item_shape _ _),?_⟩
    rw [Supplemental.complete_iff]
    simp only [Node.children,List.forall_mem_cons]
    exact ⟨rfl,(ih _ _).2,rfl,fun _ m => nomatch m⟩

theorem program_shape (n : Nat) : Script (root ((program n).parse [])) ∧
    fullyRefined (root ((program n).parse [])) = true := by
  rw [Build.root_parse]
  refine ⟨.body (statements_shape _ _ _).1,?_⟩
  rw [Supplemental.complete_iff]
  refine ⟨rfl,?_⟩
  simp only [Build.node,program,Derivation.forest,Build.call_forest,
    Node.children,List.forall_mem_singleton]
  rw [Supplemental.complete_iff]
  exact ⟨rfl,fun _ m => (List.mem_singleton.mp m).symm ▸ (statements_shape _ _ _).2⟩

theorem plain_tokens (n : Nat) : Plain (tokens n) := by
  induction n with
  | zero => exact fun _ h => nomatch h
  | succ n ih =>
    rw [tokens,plain_append]
    refine ⟨ih,?_⟩
    simp only [chunk,plain_cons]
    exact ⟨by decide,by decide,by decide,by decide,fun _ h => nomatch h⟩

theorem parsed (n : Nat) : RefinedText {} .Script [] (59 :: source n) (root ((program n).parse [])) := by
  let parse := (program n).parse []
  have steps : Steps {} .Script [] [] (semi :: tokens n) (semi :: tokens n)
      (List.replicate (semi :: tokens n).length false) (roles .other parse) := by
    apply JSONScript.Lexical.copy (by simp [Plain]) _ (by simpa using roles_count parse .other)
    exact plain_cons.mpr ⟨by decide,plain_tokens n⟩
  obtain ⟨gs,lexed⟩ := scanned n
  exact JSONScript.refined_text lexed steps (.mk .unchanged (program_shape n).2)

/-- Both derivation and contextual maximal-token scan are constructed,
so this covers an unbounded family of actual source texts. -/
theorem translated (n : Nat) (r : Realm) (opts : ScriptSyntax.Options) :
    ∃ tree body, RefinedText {} .Script [] (59 :: source n) tree ∧
      ScriptSyntax.translatedScript {r with browser := false} opts {} tree = .ok body := by
  have form := (program_shape n).1
  have refined := parsed n
  obtain ⟨body,compiled⟩ := script {r with browser := false} opts refined form
  exact ⟨_,body,refined,compiled⟩

theorem stored (p : Conformance.Profile) (web : p.realm.browser = false)
    (h : Heap) (id : Nat) (fresh : h.scripts id = none) :
    ∃ h', Runs p.dispatch h (parseScript p.realm (.points (59 :: source 2)) none p.opts)
      h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨p.realm,root ((program 2).parse []),none⟩ := by
  refine store_script (p := p) ?_ (program_shape 2).1 fresh
  apply SourceSuccess.accepted
  · change RefinedText {annexB := p.realm.browser} .Script [] _ _
    rw [web]
    exact parsed 2
  · rfl
  · apply SourceSuccess.pattern_coverage
    intro lit mem
    cases mem

end Sequence
end Checks.SourceTranslation
