module

public import Ecma262.Runtime.SourceAgreement.Localization.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Layouts
open Grammar LexicalAudit Chart.LexicalTotal

/-- Optional expansion and removal of positional assertions. Every list
retains the original call parameters and lexical categories. -/
def choices : Atom → List (List Atom)
  | .opt a => [] :: choices a
  | .look .. | .noLT => [[]]
  | a => [[a]]

def forms : List Atom → List (List Atom)
  | [] => [[]]
  | a :: xs => (choices a).flatMap fun ys => (forms xs).map (ys ++ ·)

def rows (c : Config) (nt : NT) := (productions c nt).flatMap (fun r => forms r.rhs)

inductive Fits (c : Config) (env : Env) : List Atom → List Node → Prop
  | done : Fits c env [] []
  | word (t : Token) (more : Fits c env body xs) :
      Fits c env (.word (t.text.map Fin.val) :: body) (.terminal [t] :: xs)
  | token (more : Fits c env body xs) :
      Fits c env (.token nt args :: body) (.token nt t sub :: xs)
  | call (syn : syntactic nt = true) (matchRule : Licensed c nt (bindArgs c env args) ts rest sub)
      (more : Fits c env body xs) :
      Fits c env (.call nt args :: body) (.production nt ts (bindArgs c env args) sub :: xs)

private theorem combine (h : head ∈ choices a) (k : tail ∈ forms body) :
    head ++ tail ∈ forms (a :: body) :=
  List.mem_flatMap.mpr ⟨head,h,List.mem_map.mpr ⟨tail,k,rfl⟩⟩

theorem fits (d : Derivation c (productions c) env body ts rest)
    (syn : body.all syntaxAtoms = true) : ∃ slots ∈ forms body, Fits c env slots d.forest := by
  induction d with
  | done => exact ⟨[],.head _,.done⟩
  | chars | char => simp [syntaxAtoms] at syn
  | look _ _ ih | noLT _ _ ih =>
    obtain ⟨_,m,k⟩ := ih (Bool.and_eq_true_iff.mp syn).2
    exact ⟨_,combine (head := []) (.head _) m,k⟩
  | skip _ ih =>
    obtain ⟨_,m,k⟩ := ih (Bool.and_eq_true_iff.mp syn).2
    exact ⟨_,combine (head := []) (.head _) m,k⟩
  | take _ ih =>
    obtain ⟨_,m,k⟩ := ih syn
    obtain ⟨head,p,q⟩ := List.mem_flatMap.mp m
    obtain ⟨tail,t,rfl⟩ := List.mem_map.mp q
    exact ⟨_,combine (.tail _ p) t,k⟩
  | word eq _ ih =>
    obtain ⟨_,m,k⟩ := ih (Bool.and_eq_true_iff.mp syn).2
    cases eq
    exact ⟨_,combine (head := [.word _]) (.head _) m,.word _ k⟩
  | token _ _ _ ih =>
    obtain ⟨_,m,k⟩ := ih (Bool.and_eq_true_iff.mp syn).2
    exact ⟨_,combine (head := [.token _ _]) (.head _) m,.token k⟩
  | call mem en sub check _ _ ih =>
    obtain ⟨_,m,k⟩ := ih (Bool.and_eq_true_iff.mp syn).2
    exact ⟨_,combine (head := [.call _ _]) (.head _) m,
      .call (Bool.and_eq_true_iff.mp syn).1 ⟨_,mem,en,check,sub,rfl⟩ k⟩

theorem layout (syn : syntactic nt = true) (h : Licensed c nt env ts rest xs) :
    ∃ slots ∈ rows c nt, Fits c env slots xs := by
  obtain ⟨r,m,_,_,d,rfl⟩ := h
  obtain ⟨_,k,f⟩ := fits d (Bool.and_eq_true_iff.mp (syntax_rule syn m)).1
  exact ⟨_,List.mem_flatMap.mpr ⟨r,m,k⟩,f⟩

def symbol (c : Config) (env : Env) : Atom → Tag
  | .call nt args => .call nt (bindArgs c env args)
  | .token nt _ => .token nt
  | _ => .word

theorem Fits.tags (h : Fits c env slots xs) : xs.map tag = slots.map (symbol c env) := by
  induction h <;> simp [tag,symbol, *]

def minimum : List Atom → Nat
  | [] => 0
  | a :: xs => (if Rank.emptyAtom a then 0 else 1) + minimum xs

def fixed (c : Config) : List Atom → Bool
  | [] => true
  | a :: xs => !variablePart c a && fixed c xs

theorem nullable (h : Licensed c nt env [] rest xs) : Rank.nullable nt = true := by
  obtain ⟨_,mem,_,_,d,_⟩ := h
  obtain ⟨safe,ok,_⟩ := Rank.bounds (lex := false) rfl mem
  exact ok (Rank.zero d safe rfl)

theorem Fits.lower (h : Fits c env slots xs) :
    minimum slots ≤ (xs.flatMap Node.span).length := by
  induction h with
  | done => exact Nat.le_refl _
  | word _ _ ih | token _ ih =>
    simp only [List.flatMap_cons,Node.span,List.length_append,List.length_singleton,
      minimum,Rank.emptyAtom,Bool.false_eq_true,ite_false]
    exact Nat.add_le_add_left ih _
  | @call nt _ part _ _ _ _ _ lic _ ih =>
    simp only [List.flatMap_cons,Node.span,List.length_append,minimum,Rank.emptyAtom]
    by_cases eq : Rank.nullable nt = true
    · simp only [eq,ite_true];omega
    · simp only [eq,Bool.false_eq_true,ite_false]
      have ne : part ≠ [] := by intro e;subst part;exact eq (nullable lic)
      have := List.length_pos_iff.mpr ne
      omega

theorem Fits.exactWidth (h : Fits c env slots xs) (known : fixed c slots = true) :
    (xs.flatMap Node.span).length = slots.length := by
  induction h with
  | done => rfl
  | word _ _ ih | token _ ih =>
    simp only [List.flatMap_cons,Node.span,List.length_append,List.length_nil,
      List.length_cons,ih (Bool.and_eq_true_iff.mp known).2,Nat.add_comm]
  | call _ lic _ ih =>
    have w := (Bool.and_eq_true_iff.mp known).1
    simp [variablePart] at w
    simp [Node.span,Licensed.width_one w lic,ih (Bool.and_eq_true_iff.mp known).2,Nat.add_comm]





/-- Leading and trailing fixed words, after resolving which optional
symbols are present. -/
def front : List Atom → List (List Nat)
  | .word a :: xs => a :: front xs
  | _ => []

def text (ts : Stream) := ts.map fun t => t.text.map Fin.val

theorem Fits.front (h : Fits c env slots xs) :
    Layouts.front slots <+: text (xs.flatMap Node.span) := by
  induction h with
  | done | token | call => exact List.nil_prefix
  | word _ _ ih => exact List.cons_prefix_cons.mpr ⟨rfl,ih⟩
theorem Fits.append (h : Fits c env as xs) (k : Fits c env bs ys) :
    Fits c env (as ++ bs) (xs ++ ys) := by
  induction h with
  | done => exact k
  | word t _ ih => exact .word t ih
  | token _ ih => exact .token ih
  | call syn rule _ ih => exact .call syn rule ih

theorem Fits.reverse (h : Fits c env as xs) : Fits c env as.reverse xs.reverse := by
  induction h with
  | done => exact .done
  | word t _ ih =>
    rw [List.reverse_cons,List.reverse_cons];exact ih.append (.word t .done)
  | token _ ih =>
    rw [List.reverse_cons,List.reverse_cons];exact ih.append (.token .done)
  | call syn rule _ ih =>
    rw [List.reverse_cons,List.reverse_cons];exact ih.append (.call syn rule .done)

private theorem prefixOf (h : Fits c env as xs) (f : Node → List (List Nat))
    (word : ∀ t, f (.terminal [t]) = [t.text.map Fin.val]) :
    front as <+: xs.flatMap f := by
  induction h with
  | done | token | call => exact List.nil_prefix
  | word _ _ ih =>
    rw [List.flatMap_cons,word]
    exact List.cons_prefix_cons.mpr ⟨rfl,ih⟩

theorem Fits.back (h : Fits c env slots xs) :
    Layouts.front slots.reverse <+: (text (xs.flatMap Node.span)).reverse := by
  have aux (ns : List Node) : (text (ns.flatMap Node.span)).reverse =
      ns.reverse.flatMap (fun n => (text n.span).reverse) := by
    induction ns with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons,List.reverse_cons,List.flatMap_append]
      simp [text] at ih ⊢
      exact ih
  rw [aux]
  exact prefixOf h.reverse _ (fun _ => rfl)

def prefixCompatible (x y : List Atom) :=
  (front x).isPrefixOf (front y) || (front y).isPrefixOf (front x)

def widthCompatible (c : Config) (x y : List Atom) :=
  !fixed c x || decide (minimum y ≤ x.length)

def compatible (c : Config) (x y : List Atom) :=
  widthCompatible c x y && widthCompatible c y x &&
    prefixCompatible x y && prefixCompatible x.reverse y.reverse

private theorem agree (a : front x <+: ts) (b : front y <+: ts) :
    prefixCompatible x y = true :=
  Bool.or_eq_true_iff.mpr ((List.prefix_or_prefix_of_prefix a b).imp
    List.isPrefixOf_iff_prefix.mpr List.isPrefixOf_iff_prefix.mpr)

private theorem compatibleWidth (a : Fits c env x xs) (b : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : widthCompatible c x y = true := by
  unfold widthCompatible
  cases fixedX : fixed c x
  · rfl
  · have low := b.lower
    rw [←eq,a.exactWidth fixedX] at low
    exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true low))

theorem Fits.compatible (a : Fits c env x xs) (b : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : Layouts.compatible c x y = true := by
  simp only [Layouts.compatible,Bool.and_eq_true]
  exact ⟨⟨⟨compatibleWidth a b eq,compatibleWidth b a eq.symm⟩,
    agree a.front (eq.symm ▸ b.front)⟩,agree a.back (eq.symm ▸ b.back)⟩

end Ecma262.Runtime.SourceAgreement.Localization.Layouts
