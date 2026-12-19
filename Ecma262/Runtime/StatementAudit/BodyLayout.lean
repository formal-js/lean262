module

public import Ecma262.Runtime.StatementAudit.Vars

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit SourceCode SourceAgreement.Localization Layouts Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg c : Config} {nt k : NT}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {s : Site} {path : List Nat}
  {x y n : Node}

theorem Request.checked (req : Request r n y s k)
    (ok : Accepted .script (sourceFeatures r opts) src n) (ordinary : k ≠ .ClassDeclaration) :
    accepted r opts (config r (base r) n) s.tree = .ok () := by
  have h := (local_checked ok req.occurrence (req.strict ordinary)).1
  simpa [accepted,config,base,Entry.config,Entry.goal,sourceFeatures,show (NT.Script == NT.Module) = false from rfl] using h

theorem Request.layout (req : Request r n y s k) (ordinary : k ≠ .ForInOfStatement)
    (eq : s.tree = .production k ts ρ xs) : Layout (base r) k ρ xs := by
  obtain ⟨_,_,_,_,_,_,_,_,p⟩ := req.direct
  obtain ⟨_,_,_,_,m,h⟩ := p.location
  have origin := req.original
  rw [eq] at origin
  cases Option.some.inj (h.symm.trans req.tag)
  exact origin.layout m ordinary

namespace Bodies

def kinds : List NT := [.WhileStatement,.WithStatement,.DoWhileStatement]

inductive Form : NT → List Node → Prop
  | pre (kind : j = .WhileStatement ∨ j = .WithStatement) :
      Form j [.terminal kw,.terminal lp,.production .Expression es e xs₁,.terminal rp,
        .production .Statement bs b xs₂]
  | post : Form .DoWhileStatement [.terminal kw,.production .Statement bs b xs₂,.terminal w,
      .terminal lp,.production .Expression es e xs₁,.terminal rp,.terminal endTs]

private theorem word {z : Node} (h : tag z = .word) : ∃ u, z = .terminal u := by
  cases z <;> first | contradiction | exact ⟨_,rfl⟩

private theorem call {z : Node} (h : tag z = .call k ρ) :
    ∃ u xs, z = .production k u ρ xs := by
  cases z <;> cases h; exact ⟨_,_,rfl⟩

private theorem pre (kind : k = .WhileStatement ∨ k = .WithStatement)
    (h : xs.map tag = [.word,.word,.call .Expression ρ,.word,.call .Statement σ]) :
    Form k xs := by
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at h
  obtain ⟨_,_,rfl,a,_,_,rfl,b,_,_,rfl,d,_,_,rfl,e,_,_,rfl,f,rfl⟩ := h
  obtain ⟨_,rfl⟩ := word a
  obtain ⟨_,rfl⟩ := word b
  obtain ⟨_,_,rfl⟩ := call d
  obtain ⟨_,rfl⟩ := word e
  obtain ⟨_,_,rfl⟩ := call f
  exact .pre kind

private theorem post (h : xs.map tag =
    [.word,.call .Statement σ,.word,.word,.call .Expression ρ,.word,.word]) :
    Form .DoWhileStatement xs := by
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at h
  obtain ⟨_,_,rfl,a,_,_,rfl,b,_,_,rfl,d,_,_,rfl,e,_,_,rfl,f,_,_,rfl,g,_,_,rfl,h,rfl⟩ := h
  obtain ⟨_,rfl⟩ := word a
  obtain ⟨_,_,rfl⟩ := call b
  obtain ⟨_,rfl⟩ := word d
  obtain ⟨_,rfl⟩ := word e
  obtain ⟨_,_,rfl⟩ := call f
  obtain ⟨_,rfl⟩ := word g
  obtain ⟨_,rfl⟩ := word h
  exact .post

theorem form (m : k ∈ kinds) (layout : Layout c k ρ xs) : Form k xs := by
  obtain ⟨row,member,tags⟩ := layout.row
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  all_goals cases List.mem_singleton.mp member
  · exact pre (.inl rfl) tags
  · exact pre (.inr rfl) tags
  · exact post tags

end Bodies
end Ecma262.Runtime.StatementAudit
