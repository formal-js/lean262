module

public import Ecma262.Runtime.StatementAudit.BodyLayout
public import Ecma262.Runtime.StatementAudit.BlocksNames

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar ASI SourceAgreement.Localization Layouts LoopAudit ScriptSyntax SourceCode StrictMode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def levels : List NT := [.CaseBlock,.CaseClauses,.CaseClause,.DefaultClause]

/-- Stop at statement lists and expressions. In particular the caller
does not owe independent evidence for any nodes inside a nested switch. -/
inductive Trace (s : Site) : List Nat → Node → Prop
  | root : Trace s s.path s.tree
  | child (before : Trace s path (.production k ts ρ xs))
      (level : k ∈ .SwitchStatement :: levels) (index : xs[i]? = some x) : Trace s (i::path) x

/-- A point reached through a particular switch statement. The indices
are compiler paths, in reverse source order. -/
structure Visit (r : Realm) (n : Node) (s : Site) (path : List Nat) (x : Node) : Prop where
  trace : Trace s path x
  found : AnnexC.occurrence n path.reverse = some x
  inherited : Inherit n path x
  original : Called (base r) x

inductive Row (r : Realm) (n : Node) (s : Site) (path : List Nat) :
    Nat → List Tag → List Node → Prop
  | done : Row r n s path j [] []
  | word (more : Row r n s path (j+1) tags ns) :
      Row r n s path j (.word :: tags) (.terminal t :: ns)
  | token (more : Row r n s path (j+1) tags ns) :
      Row r n s path j (.token nt :: tags) (.token nt t args :: ns)
  | call (visit : Visit r n s (j::path) (.production nt ts ρ xs))
      (more : Row r n s path (j+1) tags ns) :
      Row r n s path j (.call nt ρ :: tags) (.production nt ts ρ xs :: ns)

variable {r : Realm} {opts : Options} {c : Config} {n x y : Node} {s : Site}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {k : NT} {path : List Nat}

private theorem project (trace : Trace s path (.production k ts ρ xs))
    (found : AnnexC.occurrence n path.reverse = some (.production k ts ρ xs))
    (mode : Inherit n path (.production k ts ρ xs)) (mem : k ∈ .SwitchStatement :: levels)
    (h : Layout (base r) k ρ xs) :
    ∃ atoms ∈ rows (base r) k, Row r n s path 0 (atoms.map (symbol (base r) ρ)) xs := by
  obtain ⟨_,m,e⟩ := h.row
  refine ⟨_,m,?_⟩
  rw [←e]
  suffices ∀ i ys, (∀ j x, ys[j]? = some x → xs[i+j]? = some x) →
      Row r n s path i (ys.map tag) ys from this 0 xs (by simp)
  intro i ys
  induction ys generalizing i with
  | nil => exact fun _ => .done
  | cons x tail ih =>
    intro sub
    have next := ih (i+1) (by
      intro j y hy
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact sub (j+1) y hy)
    have index : xs[i]? = some x := sub 0 x rfl
    cases x with
    | terminal => exact .word next
    | token => exact .token next
    | production =>
      refine .call ⟨?_,?_,?_,h.calls _ (List.mem_of_getElem? index) _ _ _ _ rfl⟩ next
      · exact .child trace mem index
      · rw [List.reverse_cons]
        exact occurrence_child found index
      · intro outer rest
        rw [List.reverse_cons,List.append_assoc,mode,List.singleton_append]
        simp only [atPath,Node.children,index]
        simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl|rfl|rfl|rfl <;> cases outer <;> rfl

theorem Visit.row (visit : Visit r n s path (.production k ts ρ xs)) (mem : k ∈ levels) :
    ∃ atoms ∈ rows (base r) k, Row r n s path 0 (atoms.map (symbol (base r) ρ)) xs := by
  apply project visit.trace visit.found visit.inherited (.tail _ mem)
  have call := visit.original
  generalize eq : Node.production k ts ρ xs = z at call
  cases call with
  | @mk nt σ u rest ns target lic step marks =>
    have tags : k = nt ∧ ρ = σ := by cases step <;> cases eq <;> exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := tags
    simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at mem
    have syn : LexicalAudit.syntactic k = true := by rcases mem with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨_,m,f⟩ := layout syn lic
    have kids : ∃ ys, target = .production k u ρ ys ∧ RefinesChildren (base r) ns ys := by
      cases step with
      | unchanged => exact ⟨_,rfl,unchanged _⟩
      | production below => exact ⟨_,rfl,below⟩
      | assignment _ _ ctx =>
        rcases mem with rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at ctx
      | _ => contradiction
    obtain ⟨ys,rfl,below⟩ := kids
    rw [LegacyAudit.production] at eq
    cases eq
    obtain ⟨tags,calls⟩ := preserve_children f below marks
    exact ⟨⟨_,m,tags⟩,calls⟩

theorem Visit.checked (visit : Visit r n s path (.production k ts ρ xs)) (mem : k ∈ levels)
    (ok : Accepted .script (sourceFeatures r opts) src n) :
    accepted r opts (config r (base r) n) (.production k ts ρ xs) = .ok () := by
  have strict : atPath (scriptIsStrict n) n path.reverse = some (scriptIsStrict n) := by
    have eq := visit.inherited (scriptIsStrict n) []
    rw [List.append_nil] at eq
    rw [eq]
    simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> cases scriptIsStrict n <;> rfl
  have checked := (local_checked ok visit.found strict).1
  simpa [accepted,base,config,Entry.config,Entry.goal,sourceFeatures,
    show (NT.Script == NT.Module) = false from rfl] using checked

theorem Visit.items (visit : Visit r n s path (.production .StatementList ts ρ xs))
    (off : ρ .Return = false) :
    Items (base r) (Origin (base r)) (.production .StatementList ts ρ xs) := by
  obtain ⟨_,_,_,_,_,lic,step,eq⟩ := (visit.original.origin off (by decide)).invert
  rw [eq]
  exact (StatementAudit.items lic off).restored step _

theorem top (req : Request r n y s .SwitchStatement)
    (leaf : s.tree = .production .SwitchStatement ts ρ xs) :
    ρ .Return = false ∧
    ∃ atoms ∈ rows (base r) .SwitchStatement,
      Row r n s s.path 0 (atoms.map (symbol (base r) ρ)) xs := by
  constructor
  · obtain ⟨_,_,_,raw,step,eq⟩ := req.original
    rw [leaf] at eq
    cases raw with
    | licensed _ _ off => cases step <;> cases eq <;> exact off
  · have loc := req.occurrence
    have mode := req.inheritance
    rw [leaf] at loc mode
    exact project (by rw [←leaf]; exact .root) loc mode (.head _) (req.layout (by decide) leaf)

end Ecma262.Runtime.StatementAudit.Switch
