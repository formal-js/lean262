module

public import Ecma262.Runtime.ExportAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

inductive Article where
  | ordinary (n : Node)
  | imported (n : Node)
  | exported (n : Node) (form : Form)

def Article.node : Article → Node
  | .ordinary n | .imported n | .exported n _ => n

def Article.analyze : Article → ModuleResult ModuleSyntax
  | .ordinary _ => .ok {}
  | .imported n => importDeclarationSyntax n
  | .exported _ form => form.analyze

def Article.compile (r : Realm) (opts : Options) (i : Nat) : Article → Syntax.Translation ScriptBody
  | .ordinary n => ModuleBody.item r i n opts
  | .imported _ => .ok {code := .empty}
  | .exported _ form => translate r opts i form

inductive Item : Node → Article → Prop where
  | ordinary : Item (.production .ModuleItem ts ρ [.production .StatementListItem us σ cs])
      (.ordinary (.production .StatementListItem us σ cs))
  | imported : Item (.production .ModuleItem ts ρ [.production .ImportDeclaration us σ cs])
      (.imported (.production .ImportDeclaration us σ cs))
  | exported (decl : Declaration n form) :
      Item (.production .ModuleItem ts ρ [n]) (.exported n form)

inductive Articles : Node → List Article → Prop where
  | first (item : Item n x) : Articles (.production .ModuleItemList ts ρ [n]) [x]
  | more (prior : Articles n xs) (item : Item m x) :
      Articles (.production .ModuleItemList ts ρ [n,m]) (xs ++ [x])

inductive Document : Node → List Article → Prop where
  | empty : Document (.production .Module ts ρ []) []
  | body (items : Articles n xs) :
      Document (.production .Module ts ρ [.production .ModuleBody us σ [n]]) xs

variable {c : Config} {ρ : Env} {ts rest : Stream} {r : Rule}

private theorem item (rule : r ∈ productions c .ModuleItem)
    (d : Derivation c (productions c) ρ r.rhs ts rest) (part : Stream) :
    ∃ x, Item (.production .ModuleItem part ρ d.forest) x := by
  change _ ∈ rulesModuleItem at rule
  simp only [rulesModuleItem,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl
  · cases d; rename_i done; cases done
    exact ⟨_,.imported⟩
  · cases d with
    | @call _ _ _ _ span _ _ _ mem _ sub _ tail =>
      cases tail
      obtain ⟨_,h⟩ := declaration mem sub span
      exact ⟨_,.exported h⟩
  · cases d; rename_i done; cases done
    exact ⟨_,.ordinary⟩

private theorem articles (rule : r ∈ productions c .ModuleItemList)
    (d : Derivation c (productions c) ρ atoms ts rest)
    (rhs : atoms = r.rhs) (part : Stream) :
    ∃ xs, Articles (.production .ModuleItemList part ρ d.forest) xs := by
  change _ ∈ rulesModuleItemList at rule
  induction d generalizing r part
  all_goals simp only [rulesModuleItemList,List.mem_cons,List.not_mem_nil,or_false] at rule
  case call span _ _ _ sub _ body _ next ih _ =>
    rcases rule with rfl|rfl <;> cases rhs
    · cases next
      have first := item sub body
      obtain ⟨_,h⟩ := first span
      exact ⟨_,.first h⟩
    · obtain ⟨_,h⟩ := ih rfl span sub
      cases next with
      | @call _ _ _ _ last _ _ _ mem _ sub _ tail =>
        cases tail
        obtain ⟨_,k⟩ := item mem sub last
        exact ⟨_,.more h k⟩
  all_goals rcases rule with rfl|rfl <;> cases rhs

theorem generated_module (d : Parse c .Module args ts) : ∃ xs, Document (root d) xs := by
  cases d with
  | @call _ _ _ _ span _ _ _ rule _ sub _ tail =>
    cases tail
    change ∃ xs, Document (.production .Module (span ++ []) (bindArgs c (fun _ => false) args) sub.forest) xs
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesModule at rule
    cases List.mem_singleton.mp rule
    cases sub with
    | skip done => cases done; exact ⟨_,.empty⟩
    | take body =>
      cases body with
      | call rule _ next _ done =>
        cases done
        change _ ∈ rulesModuleBody at rule
        cases List.mem_singleton.mp rule
        simp only [Derivation.forest]
        generalize _ ++ [] = stream at next
        cases next with
        | @call _ _ _ _ part _ _ _ mem _ sub _ tail =>
          cases tail
          obtain ⟨_,h⟩ := articles mem sub rfl part
          exact ⟨_,.body h⟩

/-- The same item order drives ModuleRequests, ImportEntries, ExportEntries,
ExportedBindings, top-level declaration instantiation and evaluation. -/
inductive Assembly : List Article → ModuleSyntax → Prop where
  | empty : Assembly [] {}
  | first (one : x.analyze = .ok m) : Assembly [x] m
  | more (nonempty : xs ≠ []) (prior : Assembly xs a) (item : x.analyze = .ok b) :
      Assembly (xs ++ [x]) (a.append b)

variable {n : Node} {x : Article} {xs : List Article} {m : ModuleSyntax}

theorem Item.static (i : Item n x) : moduleSyntax n = x.analyze := by
  cases i with
  | imported | ordinary => rfl
  | exported decl =>
    have eq := decl.entries
    cases decl <;> exact eq

theorem Item.items (i : Item n x) : ModuleBody.items n = [x.node] := by cases i <;> rfl

theorem Articles.items (a : Articles n xs) : ModuleBody.items n = xs.map Article.node := by
  induction a with
  | first i =>
    change ModuleBody.items _ ++ [] = _
    rw [i.items,List.append_nil]; rfl
  | @more prior xs last x _ _ _ i ih =>
    change ModuleBody.items prior ++ (ModuleBody.items last ++ []) = _
    rw [ih,i.items,List.append_nil,List.map_append]; rfl

theorem Document.items (doc : Document n xs) : ModuleBody.items n = xs.map Article.node := by
  cases doc with
  | empty => rfl
  | @body _ _ _ _ _ _ a =>
    change (ModuleBody.items _ ++ []) ++ [] = _
    rw [a.items,List.append_nil,List.append_nil]

theorem Document.translate (doc : Document n xs) (r : Realm) (opts : Options) :
    ((ModuleBody.items n).zipIdx.mapM fun (t,i) => ModuleBody.item r i t opts) =
    (xs.zipIdx.mapM fun (a,i) => a.compile r opts i) := by
  have valid : ∀ x ∈ xs, ∃ t, Item t x := by
    cases doc with
    | empty => simp
    | body a =>
      induction a with
      | first i => exact List.forall_mem_singleton.mpr ⟨_,i⟩
      | more _ i ih => exact List.forall_mem_append.mpr ⟨ih,List.forall_mem_singleton.mpr ⟨_,i⟩⟩
  rw [doc.items]
  suffices ∀ i, ((xs.map Article.node).zipIdx i |>.mapM fun (t,j) => ModuleBody.item r j t opts) =
      ((xs.zipIdx i).mapM fun (a,j) => a.compile r opts j) from this 0
  clear doc
  induction xs with
  | nil => intro; rfl
  | cons a xs ih =>
    intro i
    obtain ⟨_,item⟩ := valid a (.head _)
    have eq : ModuleBody.item r i a.node opts = a.compile r opts i := by
      cases item with
      | ordinary | imported => rfl
      | exported decl => exact decl.compile r opts i
    simp only [List.map_cons,List.zipIdx_cons,List.mapM_cons,eq,
      ih (fun x mem => valid x (.tail _ mem))]

theorem Articles.assemble (a : Articles n xs) (ok : moduleSyntax n = .ok m) :
    Assembly xs m := by
  induction a generalizing m with
  | first i =>
    apply Assembly.first
    rw [← i.static]
    cases i <;> exact ok
  | @more prior xs last x ts ρ p i ih =>
    have eq : moduleSyntax (.production .ModuleItemList ts ρ [prior,last]) = (do
        let before ← moduleSyntax prior
        let next ← moduleSyntax last
        return before.append next) := by cases p <;> cases i <;> rfl
    rw [eq,i.static] at ok
    cases prev : moduleSyntax prior with
    | error => rw [prev] at ok; contradiction
    | ok a =>
      rw [prev] at ok
      cases act : x.analyze with
      | error => rw [act] at ok; contradiction
      | ok b =>
        rw [act] at ok
        cases ok
        exact .more (by cases p <;> simp) (ih prev) act

theorem Document.assemble (doc : Document n xs) (ok : moduleSyntax n = .ok m) :
    Assembly xs m := by
  cases doc with
  | empty => cases ok; exact .empty
  | body a =>
    apply a.assemble
    cases a <;> exact ok

end Ecma262.Runtime.ExportAudit
