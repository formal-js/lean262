module

public import Ecma262.Runtime.StatementAudit.Vars

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar SourceAgreement.Localization Layouts

inductive Arm : Node → Prop where
  | statement : Arm (.production .Statement ts ρ xs)
  | function (named : ρ .Default = false) (noReturn : ρ .Return = false) :
      Arm (.production .FunctionDeclaration ts ρ xs)

inductive Form : List Node → Prop where
  | one (yes : Arm a) :
      Form [.terminal kw,.terminal op,.production .Expression ts ρ xs,.terminal cl,a]
  | two (yes : Arm a) (no : Arm b) :
      Form [.terminal kw,.terminal op,.production .Expression ts ρ xs,.terminal cl,a,.terminal sep,b]

variable {r : Realm} {c : Config} {k : NT} {n y x : Node} {s : Site}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

private def args (kind : NT) := if kind = .Statement then
    [Argument.pass .Yield,.pass .Await,.pass .Return]
  else [.pass .Yield,.pass .Await,.off .Default]

private def branch (c : Config) (ρ : Env) (kind : NT) := Tag.call kind (bindArgs c ρ (args kind))

private def tags (c : Config) (ρ : Env) (k : NT) (tail : List Tag) :=
  [Tag.word,.word,.call .Expression (bindArgs c ρ [.on .In,.pass .Yield,.pass .Await]),
   .word,branch c ρ k] ++ tail

private def kinds := [NT.Statement,.FunctionDeclaration]

private theorem rows (m : row ∈ Layouts.rows c .IfStatement) (env : Env) :
    ∃ k ∈ kinds, ∃ tail, row.map (symbol c env) = tags c env k tail ∧
      (tail = [] ∨ ∃ l ∈ kinds, tail = [.word,branch c env l]) := by
  obtain ⟨p,mem,h⟩ := List.mem_flatMap.mp m
  change p ∈ rulesIfStatement ++ (if c.annexB && !c.strict then rulesIfStatement_B else []) at mem
  rcases List.mem_append.mp mem with a|a
  · simp only [rulesIfStatement,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl <;> cases List.mem_singleton.mp h
    · exact ⟨.Statement,by decide,_,rfl,.inr ⟨.Statement,by decide,rfl⟩⟩
    · exact ⟨.Statement,by decide,_,rfl,.inl rfl⟩
  split at a
  · simp only [rulesIfStatement_B,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl <;> cases List.mem_singleton.mp h
    · exact ⟨.FunctionDeclaration,by decide,_,rfl,.inr ⟨.Statement,by decide,rfl⟩⟩
    · exact ⟨.Statement,by decide,_,rfl,.inr ⟨.FunctionDeclaration,by decide,rfl⟩⟩
    · exact ⟨.FunctionDeclaration,by decide,_,rfl,.inr ⟨.FunctionDeclaration,by decide,rfl⟩⟩
    · exact ⟨.FunctionDeclaration,by decide,_,rfl,.inl rfl⟩
  · contradiction

private theorem word (e : xs.map tag = .word :: more) :
    ∃ w ys, xs = .terminal w :: ys ∧ ys.map tag = more := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨a,b⟩ := List.cons.inj e
    cases x <;> first | contradiction | exact ⟨_,_,rfl,b⟩

private theorem call (e : xs.map tag = .call k ρ :: more) :
    ∃ t ns ys, xs = .production k t ρ ns :: ys ∧ ys.map tag = more := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨a,b⟩ := List.cons.inj e
    cases x <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Tag.call.inj a
    exact ⟨_,_,_,rfl,b⟩

private theorem arm (m : k ∈ kinds) (e : xs.map tag = branch c ρ k :: more) :
    ∃ x ys, xs = x :: ys ∧ Arm x ∧ ys.map tag = more := by
  obtain ⟨_,_,_,rfl,tail⟩ := call e
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨_,_,rfl,.statement,tail⟩
  · exact ⟨_,_,rfl,.function rfl rfl,tail⟩

theorem form (lay : Layout c .IfStatement ρ xs) : Form xs := by
  obtain ⟨_,mem,e⟩ := lay.row
  obtain ⟨_,m,_,eq,extra⟩ := rows mem ρ
  rw [eq] at e
  simp only [tags,List.cons_append,List.nil_append] at e
  obtain ⟨_,_,rfl,a⟩ := word e
  obtain ⟨_,_,rfl,b⟩ := word a
  obtain ⟨_,_,_,rfl,d⟩ := call b
  obtain ⟨_,_,rfl,f⟩ := word d
  obtain ⟨_,_,rfl,yes,g⟩ := arm m f
  rcases extra with rfl|⟨_,m',rfl⟩
  · cases List.map_eq_nil_iff.mp g
    exact .one yes
  · obtain ⟨_,_,rfl,u⟩ := word g
    obtain ⟨_,_,rfl,no,v⟩ := arm m' u
    cases List.map_eq_nil_iff.mp v
    exact .two yes no

/-- A direct or nested conditional. Entering either arm preserves the
enclosing script's strictness and the path into the original source. -/
structure Target (r : Realm) (n : Node) (s : Site) : Prop where
  original : Origin (base r) s.tree
  tag : s.tree.symbol = some .IfStatement
  occurrence : AnnexC.occurrence n s.path.reverse = some s.tree
  inheritance : Inherit n s.path s.tree

theorem target (req : Request r n y s .IfStatement) : Target r n s :=
  ⟨req.original,req.tag,req.occurrence,req.inheritance⟩

theorem Target.production (req : Target r n s) :
    ∃ t ρ xs, s.tree = .production .IfStatement t ρ xs := by
  have h := req.tag
  obtain ⟨_,_,_,raw,step,e⟩ := req.original
  rw [e] at h ⊢
  cases raw
  cases step <;> cases h <;> exact ⟨_,_,_,rfl⟩

open StrictMode in
theorem Target.strict (req : Target r n s) :
    atPath (scriptIsStrict n) n s.path.reverse = some (scriptIsStrict n) := by
  have eq := req.inheritance (scriptIsStrict n) []
  simpa [atPath,mode,req.tag,show (NT.IfStatement == NT.ClassDeclaration) = false from rfl,
    show (NT.IfStatement == NT.ClassExpression) = false from rfl] using eq

theorem layout (req : Target r n s)
    (leaf : s.tree = .production .IfStatement ts ρ xs) : Layout (base r) .IfStatement ρ xs :=
  Origin.layout (leaf ▸ req.original) (by decide) (by decide)

/-- The statement arguments pass the parent's Return flag. The other
calls omit it. Therefore the script restriction reaches every branch. -/
theorem off (req : Target r n s) (leaf : s.tree = .production .IfStatement ts ρ xs)
    (m : Node.production .Statement u σ ns ∈ xs) : σ .Return = false := by
  have origin := req.original
  rw [leaf] at origin
  have parent : ρ .Return = false := by
    obtain ⟨_,_,_,raw,step,eq⟩ := origin
    cases raw with
    | licensed _ _ flag => cases step <;> cases eq <;> exact flag
  obtain ⟨_,h,e⟩ := (layout req leaf).row
  obtain ⟨k,kinds₁,rest,t,which⟩ := rows h ρ
  have tagMem := List.mem_map_of_mem (f := tag) m
  rw [e,t] at tagMem
  rcases which with rfl|⟨l,kinds₂,rfl⟩
  all_goals simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at kinds₁
  all_goals rcases kinds₁ with rfl|rfl
  all_goals try (simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at kinds₂; rcases kinds₂ with rfl|rfl)
  all_goals
    simp [tags,branch,tag] at tagMem <;> subst σ <;> exact parent

end Ecma262.Runtime.StatementAudit.Conditional
