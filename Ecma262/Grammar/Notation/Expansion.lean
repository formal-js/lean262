module

public import Ecma262.Grammar.Chart.Body

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Notation

variable {c : Config} {ρ π : Env} {ts rest : Stream} {nt : NT} {args : List Argument}

/-- Each formal parameter independently contributes its name or nothing
to the suffix of the expanded nonterminal. -/
def combinations : List Param → List (List Param)
  | [] => [[]]
  | p :: ps => let more := combinations ps
               more ++ more.map (p :: ·)

theorem count_combinations (ps : List Param) :
    (combinations ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [combinations,ih,Nat.pow_succ,Nat.mul_two]

theorem combinations_iff (ps : List Param) (wellFormed : ps.Nodup) (suffix : List Param) :
    suffix ∈ combinations ps ↔ ∃ env : Env, suffix = ps.filter env := by
  induction ps generalizing suffix with
  | nil => simp [combinations]
  | cons p ps ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp wellFormed
    rw [combinations,List.mem_append,List.mem_map]
    constructor
    · have extend (env : Env) (b : Bool) :
          (ps.filter fun q => if q = p then b else env q) = ps.filter env := by
        apply List.filter_congr
        intro q h
        have ne : q ≠ p := fun e => fresh (e ▸ h)
        simp [ne]
      rintro (mem | ⟨xs,mem,rfl⟩)
      · obtain ⟨env,rfl⟩ := (ih nd _).mp mem
        exact ⟨fun q => if q = p then false else env q,by rw [List.filter_cons,extend]; simp⟩
      · obtain ⟨env,rfl⟩ := (ih nd _).mp mem
        exact ⟨fun q => if q = p then true else env q,by rw [List.filter_cons,extend]; simp⟩
    · rintro ⟨env,rfl⟩
      have mem := (ih nd _).mpr ⟨env,rfl⟩
      cases h : env p
      · exact .inl (by simpa [List.filter_cons,h] using mem)
      · exact .inr ⟨_,mem,by simp [h]⟩

/-- The name of a reference is the base name followed by the enabled
parameters in the supplied order. Removing later duplicates keeps this
definition valid even for argument lists outside the printed grammar. -/
def suffix (env : Env) : List Argument → List Param
  | [] => []
  | a :: args =>
    let p := match a with | .on q | .off q | .pass q => q
    let b := match a with | .on _ => true | .off _ => false | .pass q => env q
    let more := (suffix env args).filter (· != p)
    if b then p :: more else more

theorem suffix_iff (c : Config) (env : Env) (args : List Argument) (p : Param) :
    p ∈ suffix env args ↔ bindArgs c env args p = true := by
  induction args with
  | nil => simp [suffix,bindArgs]
  | cons a args ih =>
    unfold bindArgs at ih ⊢
    cases a with
    | on q | off q | pass q =>
      by_cases eq : q = p
      · subst q; simp [suffix]; try cases env p <;> simp
      · simp [suffix,eq,Ne.symm eq,ih]; try cases env q <;> simp [Ne.symm eq,ih]

theorem explicit_suffix (c : Config) (ρ π : Env) (args : List Argument) :
    bindArgs c π ((suffix ρ args).map .on) = bindArgs c ρ args := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [←suffix_iff]
  suffices ∀ ps : List Param, p ∈ suffix π (ps.map .on) ↔ p ∈ ps by
    rw [this,suffix_iff c]
  intro ps
  induction ps with
  | nil => simp [suffix]
  | cons q qs ih =>
    by_cases eq : p = q <;> simp [suffix,eq,ih]

def enabled (params : List Param) (r : Rule) : Bool :=
  r.conditions.all fun (p,b) => params.contains p == b

theorem enabled_iff (r : Rule) :
    enabled (suffix ρ args) r = true ↔
      ∀ p b, (p,b) ∈ r.conditions → bindArgs c ρ args p = b := by
  have binding (p : Param) : (suffix ρ args).contains p = bindArgs c ρ args p :=
    Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (suffix_iff ..))
  simp only [enabled,List.all_eq_true,binding,beq_iff_eq,Prod.forall]

theorem empty_iff : Derives c ρ [] ts rest ↔ ts = rest := by
  constructor
  · rintro ⟨d⟩; cases d; rfl
  · rintro rfl; exact ⟨.done⟩

theorem alternative_iff :
    Derives c ρ [.call nt args] ts rest ↔
      ∃ (r : Rule) (part : Stream), r ∈ productions c nt ∧ ts = part ++ rest ∧
        enabled (suffix ρ args) r = true ∧
        Derives c (bindArgs c ρ args) r.rhs ts rest ∧
        r.check.holds c (spelling part) = true := by
  constructor
  · rintro ⟨d⟩
    cases d with
    | call mem ok sub check next =>
      cases next
      exact ⟨_,_,mem,rfl,(enabled_iff _).mpr ok,⟨sub⟩,check⟩
  · rintro ⟨_,_,mem,rfl,ok,⟨sub⟩,check⟩
    exact ⟨.call mem ((enabled_iff _).mp ok) sub check .done⟩

theorem call_change {args' : List Argument} (eq : bindArgs c π args' = bindArgs c ρ args) :
    Derives c ρ [.call nt args] ts rest → Derives c π [.call nt args'] ts rest := by
  rintro ⟨d⟩
  cases d with
  | call mem ok sub check next =>
    cases next
    exact ⟨.call mem (by rw [eq];exact ok) (by rw [eq];exact sub) check .done⟩

theorem token_iff : Derives c ρ [.token nt args] ts rest ↔
    ∃ t : Token, ts = t :: rest ∧ Derives c ρ [.call nt args] (input t.text) [] := by
  constructor
  · rintro ⟨d⟩; cases d with | token sub next => cases next; exact ⟨_,rfl,⟨sub⟩⟩
  · rintro ⟨_,rfl,⟨sub⟩⟩; exact ⟨.token sub .done⟩

def choices (env : Env) : Atom → List (List Atom)
  | .call n a => [[.call n ((suffix env a).map .on)]]
  | .token n a => [[.token n ((suffix env a).map .on)]]
  | .opt a => [] :: choices env a
  | a => [[a]]

theorem choices_iff (π : Env) (a : Atom) :
    Derives c ρ [a] ts rest ↔ ∃ rhs ∈ choices ρ a, Derives c π rhs ts rest := by
  induction a with
  | opt a ih =>
    simp only [choices,List.mem_cons,or_and_right,exists_or,exists_eq_left,empty_iff,←ih]
    constructor
    · rintro ⟨d⟩
      cases d with
      | skip next => cases next; exact .inl rfl
      | take next => exact .inr ⟨next⟩
    · rintro (rfl | h)
      · exact ⟨.skip .done⟩
      · obtain ⟨d⟩ := h; exact ⟨.take d⟩
  | call nt args =>
    simp only [choices,List.mem_singleton,exists_eq_left]
    exact ⟨call_change (explicit_suffix ..),call_change (explicit_suffix ..).symm⟩
  | token nt args =>
    simp only [choices,List.mem_singleton,exists_eq_left,token_iff]
    exact exists_congr fun _ => and_congr_right fun _ =>
      ⟨call_change (explicit_suffix ..),call_change (explicit_suffix ..).symm⟩
  | chars _ | word _ | char _ | noLT | look _ _ =>
    simp only [choices,List.mem_singleton,exists_eq_left]
    first
    | rw [←Chart.Body.chars_iff,←Chart.Body.chars_iff]
    | rw [←Chart.Body.word_iff,←Chart.Body.word_iff]
    | rw [←Chart.Body.char_iff,←Chart.Body.char_iff]
    | rw [←Chart.Body.noLT_iff,←Chart.Body.noLT_iff]
    | rw [←Chart.Body.look_iff,←Chart.Body.look_iff]

/-- Expand every optional occurrence independently while resolving
parameter references against the left-hand side of the production. -/
def expand (env : Env) : List Atom → List (List Atom)
  | [] => [[]]
  | a :: as => (choices env a).flatMap fun xs => (expand env as).map (xs ++ ·)

theorem expand_iff (π : Env) (body : List Atom) :
    Derives c ρ body ts rest ↔ ∃ rhs ∈ expand ρ body, Derives c π rhs ts rest := by
  induction body generalizing ts with
  | nil => simp [expand,empty_iff]
  | cons a as ih =>
    rw [Chart.Body.cons_iff]
    simp only [expand,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨mid,head,tail⟩
      obtain ⟨xs,mem,first⟩ := (choices_iff π a).mp head
      obtain ⟨ys,inc,second⟩ := ih.mp tail
      exact ⟨_,⟨xs,mem,ys,inc,rfl⟩,(Chart.Body.append_iff ..).mpr ⟨_,first,second⟩⟩
    · rintro ⟨_,⟨xs,mem,ys,inc,rfl⟩,both⟩
      obtain ⟨mid,first,second⟩ := (Chart.Body.append_iff ..).mp both
      exact ⟨mid,(choices_iff π a).mpr ⟨_,mem,first⟩,ih.mpr ⟨_,inc,second⟩⟩


def explicit : Atom → Prop
  | .opt _ => False
  | .call _ a | .token _ a => ∃ ps : List Param, a = ps.map .on
  | _ => True

private theorem chosen_explicit (a : Atom) (h : xs ∈ choices ρ a) :
    ∀ x ∈ xs, explicit x := by
  induction a generalizing xs with
  | opt a ih =>
    rcases List.mem_cons.mp h with rfl|mem
    · simp
    · exact ih mem
  | call _ _ | token _ _ =>
    simp only [choices,List.mem_singleton] at h
    subst xs
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨_,rfl⟩
  | chars _ | word _ | char _ | noLT | look _ _ =>
    simp only [choices,List.mem_singleton] at h
    subst xs
    simp [explicit]

theorem expanded_explicit (body : List Atom) (h : rhs ∈ expand ρ body) :
    ∀ x ∈ rhs, explicit x := by
  induction body generalizing rhs with
  | nil =>
    simp [expand] at h
    simp [h]
  | cons a body ih =>
    obtain ⟨xs,chosen,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,more,rfl⟩ := List.mem_map.mp mem
    intro x hx
    exact (List.mem_append.mp hx).elim (chosen_explicit a chosen x) (ih more x)

/-- The alternative list at a particular fully spelled nonterminal.
Keep checks on each expansion because a but-not exclusion is a test of
the entire matched part. -/
def alternatives (c : Config) (nt : NT) (params : List Param) : List (List Atom × Condition) :=
  ((productions c nt).filter (enabled params)).flatMap fun r =>
    (expand (fun p => params.contains p) r.rhs).map fun body => (body,r.check)

/-- At every invocation the finite expansion is interchangeable with
the compact generated grammar on the original stream and its suffix.
This applies also when a recursive invocation inspects later tokens. -/
theorem expansion_iff (π : Env) :
    Derives c ρ [.call nt args] ts rest ↔
    ∃ rhs check part, (rhs,check) ∈ alternatives c nt (suffix ρ args) ∧
      ts = part ++ rest ∧ Derives c π rhs ts rest ∧
      check.holds c (spelling part) = true := by
  have eq : (fun p => (suffix ρ args).contains p) = bindArgs c ρ args := by
    funext p
    exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (suffix_iff ..))
  rw [alternative_iff]
  unfold alternatives
  simp only [eq,List.mem_flatMap,List.mem_filter,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨r,part,mem,rfl,ok,d,chk⟩
    obtain ⟨body,h,sub⟩ := (expand_iff π _).mp d
    exact ⟨body,_,part,⟨r,⟨mem,ok⟩,body,h,rfl,rfl⟩,rfl,sub,chk⟩
  · rintro ⟨rhs,check,part,⟨r,⟨mem,ok⟩,body,h,rfl,rfl⟩,rfl,sub,chk⟩
    exact ⟨r,part,mem,rfl,ok,(expand_iff π _).mpr ⟨_,h,sub⟩,chk⟩

end Ecma262.Grammar.Notation
