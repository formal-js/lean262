module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Dispatch

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements
open Grammar Layouts Nesting

/-- The recursive hypothesis applies to shorter statement spans, and
retains the original syntax lookahead through the end of each branch. -/
def Below (limit : Nat) :=
  ∀ {c env env' ts us rest suffix xs ys n},
    Licensed c .Statement env ts rest xs → Licensed c .Statement env' us suffix ys →
    ts ++ rest = us ++ suffix → Boundary n rest → Boundary n suffix →
    ts.length < limit → ts = us

theorem Boundary.weaken (p : Boundary n rest) : n ≤ rest.length := by
  rcases p with e|⟨h,_⟩ <;> omega

theorem Boundary.before (p : Boundary n rest)
    (word : t.text.map Fin.val ≠ [102,105,110,97,108,108,121]) :
    Boundary n (t :: (more ++ rest)) := by
  refine .inr ⟨?_,?_⟩
  · have n := p.weaken
    simp only [List.length_cons,List.length_append];omega
  · rintro _ _ e
    cases e
    exact word

def Closed (ts : Stream) := Enclosure.Whole ts ∧ depth ts = 0

theorem Closed.unique (p : Closed ts) (q : Closed us) (eq : ts ++ rest = us ++ suffix) :
    ts = us := p.1.unique q.1 p.2 q.2 eq

theorem paren (a : t.text.map Fin.val = [40]) (b : u.text.map Fin.val = [41])
    (p : Licensed c .Expression env ts rest xs) : Closed (t :: (ts ++ [u])) := by
  have open' : (stamp t).1 = 1 := by rw [stamp,a];rfl
  have close : (stamp u).1 = -1 := by rw [stamp,b];rfl
  have zero : depth ts = 0 := (summary p rfl).balance
  constructor
  · apply Enclosure.pair open'
    exact (Enclosure.nonnegative rfl p).append (by
      rintro (_|⟨_,_⟩) _ _ eq
      · exact Int.le_refl _
      · simp at eq) zero
  · rw [cons,add,zero,cons,open',close];rfl

def names := [NT.Statement,.FunctionDeclaration]
def params (k : NT) := if k = .Statement then yAr else [.pass .Yield,.pass .Await,.off .Default]
def branchTag (c : Config) (env : Env) (k : NT) := Tag.call k (bindArgs c env (params k))

def Arm (c : Config) (k : NT) (ts rest : Stream) :=
  k ∈ names ∧ ∃ env sub, Licensed c k env ts rest sub

theorem Arm.kind (p : Arm c k ts rest) :
    k = (if Heads.identify (ts ++ rest) = .HoistableDeclaration then .FunctionDeclaration else .Statement) := by
  obtain ⟨m,_,_,h⟩ := p
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨yes,_⟩ := Dispatch.statement h
    split
    · rename_i bad
      rw [bad] at yes
      exact (show NT.HoistableDeclaration ∉ Heads.statements by decide) yes |>.elim
    · rfl
  · rw [Heads.plain (k := .HoistableDeclaration) (more := rest) h (by decide) rfl (by decide)]
    rfl

theorem Arm.unique (p : Arm c k ts rest) (q : Arm c l us suffix)
    (eq : ts ++ rest = us ++ suffix) (a : Boundary n rest) (b : Boundary n suffix)
    (fn : PrefixUnique .FunctionDeclaration) (small : Below bound) (lt : ts.length < bound) :
    ts = us ∧ k = l := by
  have same : k = l := p.kind.trans (by rw [eq];exact q.kind.symm)
  subst l
  obtain ⟨m,_,_,x⟩ := p
  obtain ⟨_,_,_,y⟩ := q
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨small x y eq a b lt,rfl⟩
  · exact ⟨fn x y eq a b,rfl⟩

def elseWord := [101,108,115,101]

inductive After (c : Config) (env : Env) (rest : Stream) :
    Stream → List Tag → List Nat → Prop
  | short (no : ahead [.word [elseWord]] rest = false) : After c env rest [] [] []
  | long (e : t.text.map Fin.val = elseWord) (branch : Arm c k ts rest) :
      After c env rest (t :: ts) [.word,branchTag c env k] [1,ts.length]

theorem After.boundary (p : After c env rest ts tags widths) (a : Boundary n rest) :
    Boundary n (ts ++ rest) := by
  cases p with
  | short => exact a
  | long e _ => exact a.before (by rw [e];decide)

theorem After.unique (p : After c env rest ts tags widths)
    (q : After c env' suffix us tags' widths')
    (eq : ts ++ rest = us ++ suffix) (a : Boundary n rest) (b : Boundary n suffix)
    (fn : PrefixUnique .FunctionDeclaration) (small : Below bound) (lt : ts.length < bound) :
    ts = us ∧ (env = env' → tags = tags') ∧ widths = widths' := by
  cases p with
  | short no =>
    cases q with
    | short => exact ⟨rfl,fun _ => rfl,rfl⟩
    | long e _ => simp only [List.nil_append,List.cons_append] at eq;rw [eq,ahead,e] at no;contradiction
  | long e left =>
    cases q with
    | short no => simp only [List.nil_append,List.cons_append] at eq;rw [←eq,ahead,e] at no;contradiction
    | long _ right =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := left.unique right h a b fn small (by simp at lt;omega)
      exact ⟨rfl,by rintro rfl;rfl,rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.Statements
