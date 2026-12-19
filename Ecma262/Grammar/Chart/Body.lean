module

public import Ecma262.Grammar.Chart.Body.Atom

@[expose] public section

namespace Ecma262.Grammar.Chart

variable {c : Config} {ε : Type} {ρ : Env} {ts rest : Stream} {a : Atom} {body : List Atom}

namespace Body

theorem cons_iff (a : Atom) :
    Derives c ρ (a :: body) ts rest ↔
      ∃ mid, Derives c ρ [a] ts mid ∧ Derives c ρ body mid rest := by
  induction a generalizing ts <;> constructor
  all_goals first
    | (rintro ⟨mid,⟨d⟩,⟨tail⟩⟩; cases d)
    | (rintro ⟨d⟩; cases d)
  case char.mp.char yes next => exact ⟨_,⟨.char yes .done⟩,⟨next⟩⟩
  case char.mpr.char yes next => cases next; exact ⟨.char yes tail⟩
  case chars.mp.chars yes next => exact ⟨_,⟨.chars yes .done⟩,⟨next⟩⟩
  case chars.mpr.chars yes next => cases next; exact ⟨.chars yes tail⟩
  case word.mp.word yes next => exact ⟨_,⟨.word yes .done⟩,⟨next⟩⟩
  case word.mpr.word yes next => cases next; exact ⟨.word yes tail⟩
  case noLT.mp.noLT yes next => exact ⟨_,⟨.noLT yes .done⟩,⟨next⟩⟩
  case noLT.mpr.noLT yes next => cases next; exact ⟨.noLT yes tail⟩
  case look.mp.look yes next => exact ⟨_,⟨.look yes .done⟩,⟨next⟩⟩
  case look.mpr.look yes next => cases next; exact ⟨.look yes tail⟩
  case token.mp.token sub next => exact ⟨_,⟨.token sub .done⟩,⟨next⟩⟩
  case token.mpr.token sub next => cases next; exact ⟨.token sub tail⟩
  case call.mp.call check rule enabled sub next =>
    exact ⟨_,⟨.call rule enabled sub check .done⟩,⟨next⟩⟩
  case call.mpr.call check rule enabled sub next =>
    cases next; exact ⟨.call rule enabled sub check tail⟩
  case opt.mp.skip next => exact ⟨_,⟨.skip .done⟩,⟨next⟩⟩
  case opt.mpr.skip next => cases next; exact ⟨.skip tail⟩
  case opt.mp.take next =>
    rename_i atom ih
    obtain ⟨mid,⟨one⟩,tail⟩ := (ih (ts := ts)).mp ⟨next⟩
    exact ⟨mid,⟨.take one⟩,tail⟩
  case opt.mpr.take next =>
    rename_i atom ih
    obtain ⟨both⟩ := (ih (ts := ts)).mpr ⟨_,⟨next⟩,⟨tail⟩⟩
    exact ⟨.take both⟩

theorem append_iff (left right : List Atom) :
    Derives c ρ (left ++ right) ts rest ↔
      ∃ mid, Derives c ρ left ts mid ∧ Derives c ρ right mid rest := by
  induction left generalizing ts with
  | nil =>
    constructor
    · intro valid; exact ⟨ts,⟨.done⟩,valid⟩
    · rintro ⟨mid,⟨d⟩,valid⟩; cases d; exact valid
  | cons a left ih =>
    rw [List.cons_append,cons_iff]
    constructor
    · rintro ⟨mid,first,later⟩
      obtain ⟨split,head,tail⟩ := ih.mp later
      exact ⟨split,(cons_iff a).mpr ⟨mid,first,head⟩,tail⟩
    · rintro ⟨split,before,tail⟩
      obtain ⟨mid,first,head⟩ := (cons_iff a).mp before
      exact ⟨mid,first,ih.mpr ⟨split,head,tail⟩⟩

theorem suffix (ends : Ends c ρ body ts) (mem : rest ∈ ends.val) :
    ∃ part, ts = part ++ rest := by
  obtain ⟨d⟩ := (ends.property _).mp mem
  exact d.suffix

/-- An intermediate position is identified by its full remaining stream,
including trivia on the next token. -/
abbrev Reach (c : Config) (ρ : Env) (body : List Atom) (starts : List Stream) :=
  { ends : List Stream // ∀ rest, rest ∈ ends ↔ ∃ ts ∈ starts, Derives c ρ body ts rest }

def advanceOne (find : Lookup c ε) (ρ : Env) (a : Atom) :
    (starts : List Stream) → Except ε (Reach c ρ [a] starts)
  | [] => .ok ⟨[],by simp⟩
  | ts :: more => do
    let first ← atom find ρ ts a
    let later ← advanceOne find ρ a more
    return ⟨first.val ++ later.val,by
      intro rest
      rw [List.mem_append,first.property,later.property]
      constructor
      · rintro (hit | ⟨start,mem,hit⟩)
        · exact ⟨ts,.head _,hit⟩
        · exact ⟨start,.tail _ mem,hit⟩
      · rintro ⟨start,mem,hit⟩
        rcases List.mem_cons.mp mem with eq | included
        · subst start; exact .inl hit
        · exact .inr ⟨start,included,hit⟩⟩

/-- Merge identical endpoints at every symbol. A subsequent atom can
observe the environment and remaining input, never the path that reached
that input. This avoids branching once per ambiguous derivation. -/
def walk (find : Lookup c ε) (ρ : Env) :
    (body : List Atom) → (starts : List Stream) → Except ε (Reach c ρ body starts)
  | [], starts => .ok ⟨starts,by
      intro rest
      constructor
      · intro mem; exact ⟨_,mem,⟨.done⟩⟩
      · rintro ⟨ts,mem,⟨d⟩⟩
        cases d; exact mem⟩
  | a :: body, starts => do
    let mids ← advanceOne find ρ a starts
    let ends ← walk find ρ body mids.val.eraseDups
    return ⟨ends.val,by
      intro rest
      rw [ends.property]
      constructor
      · rintro ⟨mid,mem,tail⟩
        obtain ⟨ts,member,first⟩ := (mids.property mid).mp (List.mem_eraseDups.mp mem)
        exact ⟨ts,member,(cons_iff a).mpr ⟨mid,first,tail⟩⟩
      · rintro ⟨ts,member,valid⟩
        obtain ⟨mid,first,tail⟩ := (cons_iff a).mp valid
        exact ⟨mid,List.mem_eraseDups.mpr ((mids.property mid).mpr ⟨ts,member,first⟩),tail⟩⟩

end Body

/-- All and only the endpoints of an arbitrary right-hand side, relative
to individually checked nonterminal lookups. -/
def deriveAll (find : Lookup c ε) (ρ : Env) (body : List Atom) (ts : Stream) :
    Except ε {ends : List Stream // ∀ rest, rest ∈ ends ↔ Derives c ρ body ts rest} := do
  let ends ← Body.walk find ρ body [ts]
  return ⟨ends.val,by intro rest; simp [ends.property]⟩

def derive (find : Lookup c ε) (ρ : Env) (body : List Atom) (ts rest : Stream) :
    Except ε (Decidable (Derives c ρ body ts rest)) := do
  let ends ← deriveAll find ρ body ts
  return decidable_of_iff (rest ∈ ends.val) (ends.property rest)

end Ecma262.Grammar.Chart
