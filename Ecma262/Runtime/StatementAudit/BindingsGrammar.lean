module

public import Ecma262.Runtime.SourceAgreement.Localization.Layouts
public import Ecma262.Runtime.StatementAudit.SiteInfo
public import Ecma262.Runtime.DeclarationAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Bindings
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open DeclarationAudit (listNT entryNT Entries names)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

open Layouts

def symbols : List NT :=
  [.VariableStatement,.LexicalDeclaration,.LetOrConst,.VariableDeclarationList,.BindingList,
   .VariableDeclaration,.LexicalBinding,.Initializer]

/-- A subtree with its exact pre-ASI licensed row and refinement. -/
inductive Retained (c : Config) (nt : NT) : Node → Prop
  | make {ρ ts rest xs refined} (syntaxOK : Licensed c nt ρ ts rest xs)
      (step : Refines c (.production nt ts ρ xs) refined) (mask : List Bool) :
      Retained c nt (restoreSpans mask refined)

theorem retained (origin : Origin c (.production nt ts ρ xs)) :
    Retained c nt (.production nt ts ρ xs) := by
  obtain ⟨_,_,_,_,_,p,step,eq⟩ := origin.invert
  rw [eq]
  exact .make p step _

open LegacyAudit (restored)

inductive Row (c : Config) : List Atom → List Node → Prop
  | nil : Row c [] []
  | word {ts : Stream} {xs : List Node} (value : spelling ts = w) (tail : Row c row xs) :
      Row c (.word w :: row) (.terminal ts :: xs)
  | token {nt : NT} {xs : List Node} (tail : Row c row xs) :
      Row c (.token nt args :: row) (.token nt t sub :: xs)
  | call {nt : NT} {ts : Stream} {ρ : Env} {xs : List Node} (sub : Retained c nt (.production nt ts ρ children)) (tail : Row c row xs) :
      Row c (.call nt args :: row) (.production nt ts ρ children :: xs)

theorem project (fit : Fits c ρ row xs) (refine : RefinesChildren c xs ys) (mask : List Bool) :
    Row c row (restored mask ys) := by
  induction fit generalizing mask ys with
  | done => cases refine; exact .nil
  | word t _ ih =>
    cases refine with
    | cons h more => cases h; exact .word (by simp [spelling]) (ih more _)
  | token _ ih =>
    cases refine with
    | cons h more => cases h; exact .token (ih more _)
  | @call nt _ _ _ _ _ _ _ lic _ ih =>
    cases refine with
    | cons h more =>
      have child := Retained.make lic h mask
      cases h <;> rw [LegacyAudit.production] at child <;>
        simp only [restored,LegacyAudit.production] <;> exact .call child (ih more _)

theorem projected (p : Retained c nt (.production nt ts ρ xs)) (kind : nt ∈ symbols) :
    ∃ row ∈ rows c nt, Row c row xs := by
  generalize he : Node.production nt ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic nt := by
      simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨row,m,h⟩ := layout syn lic
    refine ⟨row,m,?_⟩
    cases step with
    | unchanged => rw [LegacyAudit.production] at he; cases he; exact project h (Ecma262.Grammar.RefinesChildren.refl _ _) _
    | production below => rw [LegacyAudit.production] at he; cases he; exact project h below _
    | assignment _ _ context =>
      simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => simp [symbols] at kind


theorem head (p : Retained c .LetOrConst (.production .LetOrConst ts ρ xs)) :
    ∃ k, DeclarationAudit.disposing k = false ∧
      DeclarationAudit.Head k (.production .LetOrConst ts ρ xs) := by
  obtain ⟨row,m,h⟩ := projected p (by decide)
  change row ∈ [[Atom.word DeclarationAudit.letWord],[Atom.word DeclarationAudit.constWord]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | word w u => cases u; exact ⟨.mutable,rfl,.letHead w⟩
  · cases h with | word w u => cases u; exact ⟨.constant,rfl,.constHead w⟩

theorem lexical_shape (p : Retained c .LexicalDeclaration (.production .LexicalDeclaration ts ρ xs))
    (no : StatementErrors.containsUsing (.production .LexicalDeclaration ts ρ xs) = false) :
    ∃ k x us σ ys semi, xs = [x,.production .BindingList us σ ys,.terminal semi] ∧
      DeclarationAudit.disposing k = false ∧ DeclarationAudit.Head k x ∧
      Retained c .BindingList (.production .BindingList us σ ys) := by
  obtain ⟨row,m,h⟩ := projected p (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases h with
    | call d u =>
      obtain ⟨k,normal,w⟩ := head d
      cases u with
      | call list u =>
        cases u with
        | word _ z => cases z; exact ⟨k,_,_,_,_,_,rfl,normal,w,list⟩
  all_goals cases h with | call _ u => cases u; contradiction

theorem var_shape (p : Retained c .VariableStatement (.production .VariableStatement ts ρ xs)) :
    ∃ first us σ ys semi, xs = [.terminal first,.production .VariableDeclarationList us σ ys,.terminal semi] ∧
      spelling first = DeclarationAudit.varWord ∧
      Retained c .VariableDeclarationList (.production .VariableDeclarationList us σ ys) := by
  obtain ⟨row,m,h⟩ := projected p (by decide)
  change row ∈ [_] at m
  obtain rfl := List.mem_singleton.mp m
  cases h with
  | word w u =>
    cases u with
    | call list u =>
      cases u with
      | word _ z => cases z; exact ⟨_,_,_,_,_,rfl,w,list⟩

theorem Row.mem_retained {c : Config} {j : NT} {xs ys : List Node} {ts : Grammar.Stream} {ρ : Env}
    {atoms : List Atom} (row : Row c atoms xs) (mem : Node.production j ts ρ ys ∈ xs) :
    Retained c j (.production j ts ρ ys) := by
  induction row with
  | nil => contradiction
  | word _ _ ih | token _ ih =>
    cases mem with
    | tail _ m => exact ih m
  | call gen _ ih =>
    cases mem with
    | head => exact gen
    | tail _ m => exact ih m

end Ecma262.Runtime.StatementAudit.Bindings
