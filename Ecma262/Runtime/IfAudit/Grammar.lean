module

public import Ecma262.Grammar.StatementErrors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IfAudit
open Grammar

inductive Kind where
  | statement
  | declaration

def Kind.nt : Kind → NT
  | .statement => .Statement
  | .declaration => .FunctionDeclaration

def Kind.params : Kind → List Argument
  | .statement => [.pass .Yield,.pass .Await,.pass .Return]
  | .declaration => [.pass .Yield,.pass .Await,.off .Default]

def Kind.enabled (cfg : Config) : Kind → Prop
  | .statement => True
  | .declaration => cfg.annexB = true ∧ cfg.strict = false

def Kind.atom (kind : Kind) : Atom := .call kind.nt kind.params

def wordIf : List Nat := [105,102]
def wordElse : List Nat := [101,108,115,101]

def rule (yes : Kind) (no : Option Kind) : Rule :=
  ⟨[],[.word wordIf,.word [40],.call .Expression [.on .In,.pass .Yield,.pass .Await],
    .word [41],yes.atom] ++
      (match no with
       | none => [.look false [[.word [wordElse]]]]
       | some alt => [.word wordElse,alt.atom]),.always⟩

variable {cfg : Config} {ρ : Env} {r : Rule} {ts rest : Stream} {params : List Argument}

theorem generated (member : r ∈ productions cfg .IfStatement) :
    ∃ yes no, r = rule yes no ∧ yes.enabled cfg ∧ ∀ alt, no = some alt → alt.enabled cfg := by
  change r ∈ rulesIfStatement ++ (if cfg.annexB && !cfg.strict then rulesIfStatement_B else [])
    at member
  rcases List.mem_append.mp member with ordinary|extra
  · simp only [rulesIfStatement,List.mem_cons,List.not_mem_nil,or_false] at ordinary
    rcases ordinary with rfl|rfl
    · exact ⟨.statement,some .statement,rfl,trivial,by intro alt h; cases h; trivial⟩
    · exact ⟨.statement,none,rfl,trivial,by simp⟩
  · split at extra
    · rename_i allowed
      have on : Kind.declaration.enabled cfg := by simpa [Kind.enabled] using allowed
      simp only [rulesIfStatement_B,List.mem_cons,List.not_mem_nil,or_false] at extra
      rcases extra with rfl|rfl|rfl|rfl
      · exact ⟨.declaration,some .statement,rfl,on,by intro alt h; cases h; trivial⟩
      · exact ⟨.statement,some .declaration,rfl,trivial,by intro alt h; cases h; exact on⟩
      · exact ⟨.declaration,some .declaration,rfl,on,by intro alt h; cases h; exact on⟩
      · exact ⟨.declaration,none,rfl,on,by simp⟩
    · contradiction

theorem permitted (yes : Kind) (no : Option Kind) (first : yes.enabled cfg)
    (last : ∀ alt, no = some alt → alt.enabled cfg) : rule yes no ∈ productions cfg .IfStatement := by
  change _ ∈ rulesIfStatement ++ (if cfg.annexB && !cfg.strict then rulesIfStatement_B else [])
  rcases yes with _|_ <;> rcases no with _|(_|_)
  · exact List.mem_append_left _ (.tail _ (.head _))
  · exact List.mem_append_left _ (.head _)
  · obtain ⟨on,off⟩ := last _ rfl
    rw [on,off]
    exact List.mem_append_right _ (.tail _ (.head _))
  all_goals
    obtain ⟨on,off⟩ := first
    rw [on,off]
    apply List.mem_append_right
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact .head _
  · exact .tail _ (.tail _ (.head _))

structure Arm where
  kind : Kind
  span : Stream
  env : Env
  children : List Node

def Arm.node (a : Arm) := Node.production a.kind.nt a.span a.env a.children

structure Phrase where
  keyword : Token
  lp : Token
  span : Stream
  env : Env
  children : List Node
  rp : Token
  yes : Arm
  no : Option (Token × Arm)

def Phrase.test (f : Phrase) := Node.production .Expression f.span f.env f.children

def Phrase.nodes (f : Phrase) : List Node :=
  [.terminal [f.keyword],.terminal [f.lp],f.test,.terminal [f.rp],f.yes.node] ++
    match f.no with
    | none => []
    | some (kw,arm) => [.terminal [kw],arm.node]

def NoElse : Stream → Prop
  | [] => True
  | t :: _ => t.text.map Fin.val ≠ wordElse

structure Admitted (cfg : Config) (ρ : Env) (rest : Stream) (f : Phrase) : Prop where
  keyword : f.keyword.text.map Fin.val = wordIf
  left : f.lp.text.map Fin.val = [40]
  right : f.rp.text.map Fin.val = [41]
  test : f.env = bindArgs cfg ρ [.on .In,.pass .Yield,.pass .Await]
  yes : f.yes.kind.enabled cfg ∧ f.yes.env = bindArgs cfg ρ f.yes.kind.params
  no : match f.no with
    | none => NoElse rest
    | some (kw,arm) => kw.text.map Fin.val = wordElse ∧ arm.kind.enabled cfg ∧
      arm.env = bindArgs cfg ρ arm.kind.params

private theorem no_else (h : [[Look.word [wordElse]]].any (fun a => ahead a rest) = false) :
    NoElse rest := by
  cases rest <;> simp_all [NoElse,ahead]

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Inversion at the point of grammar invocation preserves the actual
unconsumed suffix, including when an IfStatement is nested in a branch. -/
theorem generated_shape (member : r ∈ productions cfg .IfStatement)
    (sub : Derivation cfg (productions cfg) ρ r.rhs ts rest) :
    ∃ f, sub.forest = f.nodes ∧ Admitted cfg ρ rest f := by
  obtain ⟨yes,no,rfl,first,last⟩ := generated member
  cases sub with
  | word kw more =>
    cases more with
    | word lp test =>
      cases test with
      | call _ _ _ _ after =>
        cases after with
        | word rp thenPart =>
          cases thenPart with
          | call _ _ _ _ suffix =>
            cases no with
            | none =>
              cases suffix with
              | look guard endIf =>
                cases endIf
                exact ⟨⟨_,_,_,_,_,_,⟨yes,_,_,_⟩,none⟩,rfl,
                  kw,lp,rp,rfl,⟨first,rfl⟩,no_else guard⟩
            | some alt =>
              cases suffix with
              | word otherwise next =>
                cases next with
                | call _ _ _ _ endIf =>
                  cases endIf
                  exact ⟨⟨_,_,_,_,_,_,⟨yes,_,_,_⟩,some (_,⟨alt,_,_,_⟩)⟩,rfl,
                    kw,lp,rp,rfl,⟨first,rfl⟩,otherwise,last _ rfl,rfl⟩

theorem parsed (d : Parse cfg .IfStatement params ts) :
    ∃ f, (root d).children = f.nodes ∧ Admitted cfg (bindArgs cfg (fun _ => false) params) [] f := by
  cases d with
  | call member _ sub _ tail =>
    cases tail
    exact generated_shape member sub

/-- An outer else token cannot be left behind by a nearer unmatched
if, even when preceded by a line terminator. -/
theorem nearest {t : Token} (word : t.text.map Fin.val = wordElse)
    (member : r ∈ productions cfg .IfStatement)
    (sub : Derivation cfg (productions cfg) ρ r.rhs ts (t :: rest)) :
    ∃ f : Phrase, sub.forest = f.nodes ∧ ∃ kw arm, f.no = some (kw,arm) := by
  obtain ⟨f,eq,legal⟩ := generated_shape member sub
  have last := legal.no
  cases shape : f.no with
  | none =>
    rw [shape] at last
    exact False.elim (last word)
  | some pair => exact ⟨f,eq,_,_,shape⟩

end Ecma262.Runtime.IfAudit
