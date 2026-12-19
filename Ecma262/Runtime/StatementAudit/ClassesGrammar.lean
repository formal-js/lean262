module

public import Ecma262.Runtime.StatementAudit.ClassesScope

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Classes
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization Layouts

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node}
    {s : Site} {nt k : NT} {ts us : Stream} {ρ σ : Env} {xs : List Node}

def levels : List NT := [.ClassTail,.ClassHeritage,.ClassBody,.ClassElementList]

theorem called_layout (call : Called c (.production nt ts ρ xs)) (kind : nt ∈ NT.ClassDeclaration :: NT.ClassElement :: levels) :
    Layout c nt ρ xs := by
  generalize eq : Node.production nt ts ρ xs = n at call
  cases call with
  | @mk k σ u rest ns z p step marks =>
    have tags : nt = k ∧ ρ = σ := by cases step <;> cases eq <;> exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := tags
    simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at kind
    have syn : LexicalAudit.syntactic nt = true := by rcases kind with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨atoms,member,fit⟩ := Layouts.layout syn p
    have kids : ∃ ys, z = .production nt u ρ ys ∧ RefinesChildren c ns ys := by
      cases step with
      | unchanged => exact ⟨_,rfl,unchanged _⟩
      | production below => exact ⟨_,rfl,below⟩
      | assignment _ _ ctx =>
        rcases kind with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at ctx
      | _ => contradiction
    obtain ⟨ys,rfl,below⟩ := kids
    rw [LegacyAudit.production] at eq
    cases eq
    obtain ⟨tags,calls⟩ := preserve_children fit below marks
    exact ⟨⟨_,member,tags⟩,calls⟩

inductive Row (c : Config) : List Tag → List Node → Prop
  | done : Row c [] []
  | word {ts : Stream} (more : Row c tags ns) : Row c (.word :: tags) (.terminal ts :: ns)
  | token (more : Row c tags ns) : Row c (.token goal :: tags) (.token goal t args :: ns)
  | call {nt : NT} {ts : Stream} {ρ : Env} {xs : List Node}
      (license : Called c (.production nt ts ρ xs)) (more : Row c tags ns) :
      Row c (.call nt ρ :: tags) (.production nt ts ρ xs :: ns)

theorem projection (ok : Layout c nt ρ xs) :
    ∃ row ∈ rows c nt, Row c (row.map (symbol c ρ)) xs := by
  obtain ⟨⟨row,m,tags⟩,calls⟩ := ok
  refine ⟨_,m,?_⟩
  rw [← tags]
  clear tags
  induction xs with
  | nil => exact .done
  | cons head tail ih =>
    have more := ih fun _ mem => calls _ (.tail _ mem)
    cases head with
    | terminal => exact .word more
    | token => exact .token more
    | production => exact .call (calls _ (.head _) _ _ _ _ rfl) more

def env (c : Config) (ρ : Env) := bindArgs c ρ [.pass .Yield,.pass .Await]

theorem named (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration)
    (leaf : s.tree = .production .ClassDeclaration ts ρ xs) :
    Row (base r) [.word,.call .BindingIdentifier (env (base r) ρ),.call .ClassTail (env (base r) ρ)] xs := by
  have off := (located req leaf).2
  obtain ⟨ns,names⟩ := bound ok req
  have origin := req.original
  rw [leaf] at origin names
  obtain ⟨row,m,h⟩ := projection (origin.layout (by decide) (by decide))
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact h
  · cases h with | word h =>
    cases h with | call _ z =>
    cases z
    have bad : ρ .Default = true := by
      cases e : ρ .Default
      · change (do
          unless ρ .Default && ([NT.ClassTail] == [NT.ClassTail]) do throw (.invalidTree (some .ClassDeclaration))
          return [syntheticDefault] : ModuleResult (List JSString)) = _ at names
        rw [e] at names; contradiction
      · rfl
    exact False.elim (Bool.noConfusion (off.symm.trans bad))

theorem tail (h : Called c (.production .ClassTail ts ρ xs)) :
    let child := env c ρ
    Row c [.word,.word] xs ∨ Row c [.word,.call .ClassBody child,.word] xs ∨
    Row c [.call .ClassHeritage child,.word,.word] xs ∨
    Row c [.call .ClassHeritage child,.word,.call .ClassBody child,.word] xs := by
  obtain ⟨row,m,shape⟩ := projection (called_layout h (by decide))
  change row ∈ [_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact .inl shape
  · exact .inr (.inl shape)
  · exact .inr (.inr (.inl shape))
  · exact .inr (.inr (.inr shape))

theorem heritage (h : Called c (.production .ClassHeritage ts ρ xs)) :
    Row c [.word,.call .LeftHandSideExpression (env c ρ)] xs := by
  obtain ⟨row,m,shape⟩ := projection (called_layout h (by decide))
  change row ∈ [_] at m
  cases List.mem_singleton.mp m
  exact shape

theorem body (h : Called c (.production .ClassBody ts ρ xs)) :
    Row c [.call .ClassElementList (env c ρ)] xs := by
  obtain ⟨row,m,shape⟩ := projection (called_layout h (by decide))
  change row ∈ [_] at m
  cases List.mem_singleton.mp m
  exact shape

theorem elements (h : Called c (.production .ClassElementList ts ρ xs)) :
    Row c [.call .ClassElement (env c ρ)] xs ∨
    Row c [.call .ClassElementList (env c ρ),.call .ClassElement (env c ρ)] xs := by
  obtain ⟨row,m,shape⟩ := projection (called_layout h (by decide))
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact .inl shape
  · exact .inr shape

end Ecma262.Runtime.StatementAudit.Classes
