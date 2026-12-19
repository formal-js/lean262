module

public import Ecma262.Runtime.LiteralBounds.Proofs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralBounds.Repeated
open Grammar

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private abbrev D := Derivation {} (productions {}) (fun _ => false)

/-- A lexical derivation carrying the exact tree observed by TV and TRV.
The continuation accounts for the closing delimiter and unconsumed input. -/
def Matches (nt : NT) (src : Source) (node : Node) :=
  ∀ {body rest finish} (next : D body rest finish),
    ∃ d : D (.call nt [] :: body) (input src ++ rest) finish, d.forest = node :: next.forest

private def make (nt : NT) (src : Source) (children : List Node) :=
  Node.production nt (input src) (fun _ => false) children

structure Character (src : Source) (cooked : Units) where
  node : Node
  matched : Matches .TemplateCharacter src node
  value : Template.cookedUnits node = some cooked
  valid : node.contains .NotEscapeSequence = false

/-- The backslash and line feed of a line continuation contribute two
raw units and no cooked units. -/
def continuation : Character [92,10] [] where
  node := make .TemplateCharacter [92,10] [make .LineContinuation [92,10]
    [.terminal (input [92]),make .LineTerminatorSequence [10] [.terminal (input [10])]]]
  matched := by
    intro body rest finish next
    refine ⟨Derivation.call (part := input [92,10]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
      (Derivation.call (part := input [92,10]) (ts := rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) (.chars (ps := [92]) (ts := input [10] ++ rest) rfl
          (Derivation.call (part := input [10]) (ts := rest) (r := ⟨[],_,.always⟩)
            (.head _) (by simp) (.chars (ps := [10]) (ts := rest) rfl .done) rfl .done))
        rfl .done) rfl next,rfl⟩
  value := rfl
  valid := rfl

/-- A single source code point that contributes two units to both values. -/
def astral : Character [0x10000] [0xD800,0xDC00] where
  node := make .TemplateCharacter [0x10000]
    [make .SourceCharacter [0x10000] [.terminal (input [0x10000])]]
  matched := by
    intro body rest finish next
    exact ⟨Derivation.call (part := input [0x10000]) (ts := rest) (r := ⟨[],_,_⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp)
      (Derivation.call (part := input [0x10000]) (ts := rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) (.char (p := 0x10000) rfl .done) rfl .done)
      rfl next,rfl⟩
  value := rfl
  valid := rfl

def copies (xs : List α) : Nat → List α
  | 0 => []
  | n+1 => xs ++ copies xs n

theorem length_copies (xs : List α) (n : Nat) : (copies xs n).length = n * xs.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies,ih,Nat.succ_mul,Nat.add_comm]

private def collect (items : List (Option Units)) : Option Units := do
  return (← items.mapM id).flatten

variable {src : Source} {us : Units}

theorem characters (ch : Character src us) (n : Nat) :
    ∃ t, Matches .TemplateCharacters (copies src (n+1)) t ∧
      t.span = input (copies src (n+1)) ∧ t.contains .NotEscapeSequence = false ∧
      Template.cookedUnits t = some (copies us (n+1)) := by
  induction n with
  | zero =>
    simp only [copies,List.append_nil]
    refine ⟨make .TemplateCharacters src [ch.node],?_,rfl,?_,?_⟩
    · intro body rest finish next
      obtain ⟨d,eq⟩ := ch.matched (rest := rest) (.skip (a := .call .TemplateCharacters []) .done)
      exact ⟨Derivation.call (part := input src) (ts := rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) d rfl next,by change make .TemplateCharacters src d.forest :: next.forest = _; rw [eq]; rfl⟩
    · change (false || [ch.node.contains .NotEscapeSequence].any id) = false
      rw [ch.valid]; rfl
    · change collect [Template.cookedUnits ch.node] = some us
      simp [ch.value,collect]
  | succ n ih =>
    obtain ⟨tail,m,_,valid,v⟩ := ih
    refine ⟨make .TemplateCharacters (copies src (n+2)) [ch.node,tail],?_,rfl,?_,?_⟩
    · intro body rest finish next
      obtain ⟨prev,eq⟩ := m (rest := rest) .done
      obtain ⟨d,dEq⟩ := ch.matched (.take prev)
      have text : input (copies src (n+2)) ++ rest =
          input src ++ (input (copies src (n+1)) ++ rest) := by
        rw [copies,input,List.map_append,List.append_assoc]; rfl
      have inside : ∃ d : D [.call .TemplateCharacter [],.opt (.call .TemplateCharacters [])]
            (input (copies src (n+2)) ++ rest) rest, d.forest = [ch.node,tail] := by
        rw [text]
        exact ⟨d,by rw [dEq,Derivation.forest,eq]; rfl⟩
      obtain ⟨sub,f⟩ := inside
      exact ⟨Derivation.call (part := input (copies src (n+2))) (ts := rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) sub rfl next,by change make .TemplateCharacters (copies src (n+2)) sub.forest :: next.forest = _; rw [f]⟩
    · change (false || [ch.node.contains .NotEscapeSequence,tail.contains .NotEscapeSequence].any id) = false
      rw [ch.valid,valid]; rfl
    · change collect [Template.cookedUnits ch.node,Template.cookedUnits tail] = _
      rw [copies]
      simp [ch.value,v,collect]

def token (src : Source) : Token := ⟨[96] ++ src ++ [96],false,[]⟩

def params (tagged : Bool) : List Argument :=
  [.off .Yield,.off .Await,if tagged then .on .Tagged else .off .Tagged]

/-- These are actual derivations of TemplateLiteral in the generated
grammar. The size parameter never needs to be unfolded by the kernel. -/
theorem literal (ch : Character src us) (n : Nat) (tagged : Bool) :
    ∃ d : Parse {} .TemplateLiteral (params tagged) [token (copies src (n+1))],
    ∃ t, templateTokens (root d) = [t] ∧ validTemplate (root d) = true ∧
      t.contains .NotEscapeSequence = false ∧
      Template.rawComponent t = some (Template.rawUnits (copies src (n+1))) ∧
      Template.cookedUnits t = some (copies us (n+1)) := by
  let txt := copies src (n+1)
  obtain ⟨chars,matchChars,span,ok,v⟩ := characters ch n
  let tick := Node.terminal (input [96])
  let tok := token txt
  let body := make .NoSubstitutionTemplate tok.text [tick,chars,tick]
  let t := Node.token .NoSubstitutionTemplate tok [body]
  let env := bindArgs {} (fun _ => false) (params tagged)
  let rhs : List Atom := [.chars [96],.opt (.call .TemplateCharacters []),.chars [96]]
  have inside : ∃ sub : D rhs (input tok.text ++ []) [], sub.forest = [tick,chars,tick] := by
    obtain ⟨d,eq⟩ := matchChars (Derivation.chars (text := [96]) (ps := [96]) (ts := []) rfl .done)
    have split : input tok.text ++ [] = input [96] ++ (input txt ++ (input [96] ++ [])) := by
      simp only [tok,token,input,List.map_append,List.append_assoc]
    rw [split]
    exact ⟨.chars (ps := [96]) (ts := input txt ++ (input [96] ++ [])) rfl (.take d),
      by change tick :: d.forest = _; rw [eq]; rfl⟩
  obtain ⟨sub,subEq⟩ := inside
  have lexical : ∃ d : Derivation {} (productions {}) env [.call .NoSubstitutionTemplate []]
        (input tok.text) [], d.forest = [body] := by
    rw [← List.append_nil (input tok.text)]
    exact ⟨Derivation.call (part := input tok.text) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) sub rfl .done,by
        change [make .NoSubstitutionTemplate tok.text sub.forest] = [body]
        rw [subEq]⟩
  obtain ⟨lex,lexEq⟩ := lexical
  let d : Parse {} .TemplateLiteral (params tagged) [tok] :=
    Derivation.call (part := [tok]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.token (t := tok) lex .done) rfl .done
  have tree : root d = Node.production .TemplateLiteral [tok] env [t] := by
    change Node.production .TemplateLiteral [tok] env [.token .NoSubstitutionTemplate tok lex.forest] = _
    rw [lexEq]
  have escape : t.contains .NotEscapeSequence = false := by
    change (false || [false || [false,chars.contains .NotEscapeSequence,false].any id].any id) = false
    rw [ok]; rfl
  refine ⟨d,t,?_,?_,escape,?_,?_⟩
  · rw [tree]; rfl
  · rw [tree]
    change (true && (env .Tagged || (!(t.contains .NotEscapeSequence) && true))) = true
    simp [escape]
  · change some (Template.rawUnits (chars.span.flatMap Token.text)) = _
    rw [span]
    simp [input,List.flatMap_map]
  · change collect [collect [some [],Template.cookedUnits chars,some []]] = _
    simp [v,collect]

theorem raw_continuation (n : Nat) :
    (Template.rawUnits (copies [92,10] n)).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (92 :: 10 :: Template.rawUnits (copies [92,10] n)).length = _
    rw [List.length_cons,List.length_cons,ih]; omega

theorem raw_astral (n : Nat) :
    (Template.rawUnits (copies [0x10000] n)).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (0xD800 :: 0xDC00 :: Template.rawUnits (copies [0x10000] n)).length = _
    rw [List.length_cons,List.length_cons,ih]; omega

end Ecma262.Runtime.LiteralBounds.Repeated
