module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Block

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements
open Grammar Layouts

def noFinally (ts : Stream) :=
  ∀ t tail, ts = t :: tail → t.text.map Fin.val ≠ [102,105,110,97,108,108,121]

/-- At a list boundary the suffix is either the supplied external
context, or starts with another item. In the latter case it cannot
start with the reserved word finally. This distinction is necessary
because the grammar of TryStatement allows Catch without Finally. -/
def Boundary (n : Nat) (rest : Stream) :=
  rest.length = n ∨ (n < rest.length ∧ noFinally rest)

def PrefixUnique (nt : NT) :=
  ∀ {c env env' ts us rest suffix xs ys n},
    Licensed c nt env ts rest xs → Licensed c nt env' us suffix ys →
    ts ++ rest = us ++ suffix → Boundary n rest → Boundary n suffix → ts = us

def ItemStart (nt : NT) :=
  ∀ {c env ts rest xs}, Licensed c nt env ts rest xs → noFinally (ts ++ rest)

/-- The widths are recorded right to left, following the grammar's
left recursion. Every item sees the entire actual right suffix. -/
inductive Segments (c : Config) (nt : NT) (rest : Stream) : Stream → List Nat → Prop
  | nil : Segments c nt rest [] []
  | more (h : Licensed c nt env ts (us ++ rest) xs) (tail : Segments c nt rest us ks) :
      Segments c nt rest (ts ++ us) (ks ++ [ts.length])

theorem Segments.append (a : Segments c nt (ys ++ rest) xs ns)
    (b : Segments c nt rest ys ms) : Segments c nt rest (xs ++ ys) (ms ++ ns) := by
  induction a with
  | nil => simpa using b
  | more h _ ih =>
    rw [List.append_assoc,←List.append_assoc ms]
    rw [←List.append_assoc] at h
    exact .more h ih

theorem Segments.boundary (p : Segments c nt rest ts ns) (start : ItemStart nt)
    (nonempty : Chart.LexicalTotal.Rank.nullable nt = false) :
    Boundary rest.length (ts ++ rest) := by
  cases p with
  | nil => exact .inl rfl
  | more h tail =>
    rw [List.append_assoc]
    have pos := Switch.positive h nonempty
    exact .inr ⟨by simp only [List.length_append];omega,start h⟩

theorem Segments.unique (p : Segments c nt rest ts ns) (q : Segments c nt rest ts ms)
    (start : ItemStart nt) (nonempty : Chart.LexicalTotal.Rank.nullable nt = false)
    (unique : PrefixUnique nt) : ns = ms := by
  induction p generalizing ms with
  | nil =>
    generalize eq : ([] : Stream) = ts at q
    cases q with
    | nil => rfl
    | more h _ =>
      have pos := Switch.positive h nonempty
      cases (List.append_eq_nil_iff.mp eq.symm).1
      exact (Nat.lt_irrefl _ pos).elim
  | @more _ left right _ ks p tail ih =>
    generalize eq : left ++ right = ts at q
    cases q with
    | nil =>
      have pos := Switch.positive p nonempty
      cases (List.append_eq_nil_iff.mp eq).1
      exact (Nat.lt_irrefl _ pos).elim
    | more h more =>
      have streams := congrArg (· ++ rest) eq
      simp only [List.append_assoc] at streams
      obtain rfl := unique p h streams (tail.boundary start nonempty) (more.boundary start nonempty)
      cases List.append_cancel_left eq
      rw [ih more]

def listRows (nt item : NT) (args : List Argument) : List (List Atom) :=
  [[.call item args],[.call nt args,.call item args]]

def listRow (nt item : NT) (args : List Argument) (more : List Nat) :=
  if more.isEmpty then [Atom.call item args] else [.call nt args,.call item args]

def listWidths (len last : Nat) (more : List Nat) :=
  if more.isEmpty then [last] else [len-last,last]

set_option maxRecDepth 4096 in
theorem segment (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (rule : rows c nt = listRows nt item args) :
    ∃ k ks, Segments c item rest ts (k :: ks) ∧ Fits c env (listRow nt item args ks) xs ∧
      xs.map width = listWidths ts.length k ks := by
  obtain ⟨_,m,h⟩ := layout syn p
  rw [rule] at m
  simp only [listRows,List.mem_cons,List.not_mem_nil,or_false] at m
  have span := p.span
  have valid := p.children syn
  rcases m with rfl|rfl
  · have g := h
    cases h with
    | @call _ _ part _ _ _ _ _ _ tail =>
      cases tail
      cases valid.head with
      | call _ lic =>
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
        subst ts
        exact ⟨part.length,[],by simpa using (Segments.more lic Segments.nil),g,rfl⟩
  · have g := h
    cases h with
    | @call _ _ left _ _ _ _ _ _ next =>
      cases next with
      | @call _ _ right _ _ _ _ _ _ tail =>
        cases tail
        cases valid.head with
        | call _ first =>
          cases valid.tail.head with
          | call _ second =>
            simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span first
            subst ts
            obtain ⟨k,ks,a,_,_⟩ := segment first syn rule
            have b : Segments c item rest right [right.length] :=
              by simpa using (Segments.more second Segments.nil)
            exact ⟨right.length,k :: ks,a.append b,g,by
              rw [List.length_append,listWidths]
              simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,Nat.add_sub_cancel]
              rfl⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem listStable (syn : LexicalAudit.syntactic nt)
    (rule : ∀ c, rows c nt = listRows nt item args)
    (start : ItemStart item) (nonempty : Chart.LexicalTotal.Rank.nullable item = false)
    (unique : PrefixUnique item) : Stable nt := by
  intro _ _ _ _ _ _ p q
  obtain ⟨_,_,a,f,b⟩ := segment p syn (rule _)
  obtain ⟨_,_,u,g,v⟩ := segment q syn (rule _)
  obtain ⟨rfl,rfl⟩ := List.cons.inj (a.unique u start nonempty unique)
  exact ⟨f.tags.trans g.tags.symm,b.trans v.symm⟩

theorem statements (start : ItemStart .StatementListItem)
    (unique : PrefixUnique .StatementListItem) : Stable .StatementList :=
  listStable (args := yAr) rfl (fun _ => rfl) start rfl unique

theorem modules (start : ItemStart .ModuleItem)
    (unique : PrefixUnique .ModuleItem) : Stable .ModuleItemList :=
  listStable (args := []) rfl (fun _ => rfl) start rfl unique

end Ecma262.Runtime.SourceAgreement.Localization.Statements
