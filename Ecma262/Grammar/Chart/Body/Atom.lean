module

public import Ecma262.Grammar.Chart.Verify

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Body

variable {c : Config} {ε : Type} {ρ : Env} {ts rest : Stream} {a : Atom} {body : List Atom}

/-- The endpoint relation records existence. No choice between different
parse trees with the same endpoint is needed or implied. -/
abbrev Ends (c : Config) (ρ : Env) (body : List Atom) (ts : Stream) :=
  { ends : List Stream // ∀ rest, rest ∈ ends ↔ Derives c ρ body ts rest }

/-- A call uses the environment of the referring production. For a
token the caller tests for full consumption of its lexical substream. -/
def call (find : Lookup c ε) (ρ : Env) (nt : NT) (args : List Argument) (ts : Stream) :
    Except ε (Ends c ρ [.call nt args] ts) := do
  let rows ← find ⟨nt,bindArgs c ρ args,ts⟩
  return ⟨rows.val.map Reply.rest, by
    intro rest
    rw [List.mem_map]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact ⟨a.prepend .done⟩
    · rintro ⟨d⟩
      exact rows.property _ _ _ _ _ rfl d⟩

def tokenByLookup (find : Lookup c ε) (ρ : Env) (nt : NT) (args : List Argument) :
    (ts : Stream) → Except ε (Ends c ρ [.token nt args] ts)
  | [] => .ok ⟨[], by
      intro rest
      constructor
      · intro mem; contradiction
      · rintro ⟨d⟩; cases d⟩
  | t :: more => do
    let rows ← call find ρ nt args (input t.text)
    if ok : [] ∈ rows.val then
      return ⟨[more], by
        intro rest
        rw [List.mem_singleton]
        constructor
        · rintro rfl
          obtain ⟨d⟩ := (rows.property _).mp ok
          exact ⟨.token d .done⟩
        · rintro ⟨d⟩; cases d with | token _ next => cases next; rfl⟩
    else
      return ⟨[], by
        intro rest
        constructor
        · intro mem; contradiction
        · rintro ⟨d⟩
          cases d with
          | token sub _ => exact False.elim (ok ((rows.property _).mpr ⟨sub⟩))⟩

/-- Token endpoints discard the lexical tree, but they require the same
complete derivation as expansion. A missing lexical cache entry need
not force another chart for an already recognized literal. -/
private def witnessed (t : Token) (more : Stream)
    (d : D c ρ [.call nt args] (input t.text) []) :
    Ends c ρ [.token nt args] (t :: more) :=
  ⟨[more],by
    intro rest
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨.token d .done⟩
    · rintro ⟨p⟩; cases p with | token _ next => cases next; rfl⟩

def token (find : Lookup c ε) (ρ : Env) (nt : NT) (args : List Argument) :
    (ts : Stream) → Except ε (Ends c ρ [.token nt args] ts)
  | [] => tokenByLookup find ρ nt args []
  | t :: more =>
    match SingleExpression.derive c ρ args nt t.text with
    | none => tokenByLookup find ρ nt args (t :: more)
    | some d => .ok (witnessed t more d)

theorem token_preserves {find : Lookup c ε} {nt : NT} {args : List Argument}
    {ends : Ends c ρ [.token nt args] ts}
    (ok : tokenByLookup find ρ nt args ts = .ok ends) :
    token find ρ nt args ts = .ok ends := by
  cases ts with
  | nil => exact ok
  | cons t more =>
    rw [token]
    split
    · exact ok
    · rename_i d _
      rw [tokenByLookup] at ok
      cases h : call find ρ nt args (input t.text) with
      | error => simp [h,Bind.bind,Except.bind] at ok
      | ok rows =>
        have full := (rows.property []).mpr ⟨d⟩
        simp only [h,Bind.bind,Except.bind,dite_eq_left full,pure,Except.pure] at ok
        cases ok
        rfl

def charTail (k : Class) : Stream → Option Stream
  | ⟨[p],false,[]⟩ :: more => if k.accepts p then some more else none
  | _ => none

theorem char_iff (k : Class) : charTail k ts = some rest ↔ Derives c ρ [.char k] ts rest := by
  constructor
  · unfold charTail
    split
    next p more =>
      split
      next yes => intro eq; cases eq; exact ⟨.char yes .done⟩
      · intro eq; contradiction
    · intro eq; contradiction
  · rintro ⟨d⟩
    cases d with
    | char ok next => cases next; rw [charTail,ite_eq_left ok]

def wordTail (text : List Nat) : Stream → Option Stream
  | t :: more => if t.text.map Fin.val = text then some more else none
  | _ => none

theorem word_iff (text : List Nat) :
    wordTail text ts = some rest ↔ Derives c ρ [.word text] ts rest := by
  constructor
  · unfold wordTail
    split
    next t more =>
      split
      next yes => intro eq; cases eq; exact ⟨.word yes .done⟩
      · intro eq; contradiction
    · intro eq; contradiction
  · rintro ⟨d⟩
    cases d with
    | word ok next => cases next; rw [wordTail,ite_eq_left ok]

def charsTail (text : List Nat) (ts : Stream) : Option Stream :=
  let ps := (ts.take text.length).flatMap Token.text
  let more := ts.drop text.length
  if ps.map Fin.val = text ∧ ts = input ps ++ more then some more else none

theorem chars_iff (text : List Nat) :
    charsTail text ts = some rest ↔ Derives c ρ [.chars text] ts rest := by
  constructor
  · unfold charsTail
    dsimp only
    split
    next valid =>
      intro eq
      have endEq := Option.some.inj eq
      rw [← endEq]
      exact Eq.mp (congrArg (fun start => Derives c ρ [.chars text] start
          (ts.drop text.length)) valid.2.symm) ⟨.chars valid.1 .done⟩
    · intro eq; contradiction
  · rintro ⟨d⟩
    cases d with
    | @chars _ _ _ more _ ps ok next =>
      cases next
      subst text
      obtain ⟨left,right⟩ := Verify.chars_case rest ps
      simp only [charsTail,left,right,true_and,ite_true]

theorem noLT_iff :
    (if sameLine ts then some ts else none) = some rest ↔ Derives c ρ [.noLT] ts rest := by
  constructor
  · split
    next ok => intro eq; cases eq; exact ⟨.noLT ok .done⟩
    · intro eq; contradiction
  · rintro ⟨d⟩
    cases d with
    | noLT ok next => cases next; rw [ite_eq_left ok]

theorem look_iff (b : Bool) (alts : List (List Look)) :
    (if alts.any (fun a => ahead a ts) = b then some ts else none) = some rest ↔
      Derives c ρ [.look b alts] ts rest := by
  constructor
  · split
    next ok => intro eq; cases eq; exact ⟨.look ok .done⟩
    · intro eq; contradiction
  · rintro ⟨d⟩
    cases d with
    | look ok next => cases next; rw [ite_eq_left ok]

def terminal (tail : Option Stream)
    (exactMatch : ∀ rest, tail = some rest ↔ Derives c ρ [a] ts rest) : Ends c ρ [a] ts :=
  ⟨tail.toList,by intro rest; rw [← exactMatch]; simp⟩

def optional (more : Ends c ρ [a] ts) : Ends c ρ [.opt a] ts :=
  ⟨(ts :: more.val).eraseDups,by
    intro rest
    rw [List.mem_eraseDups,List.mem_cons,more.property]
    constructor
    · rintro (rfl | someD)
      · exact ⟨.skip .done⟩
      · obtain ⟨d⟩ := someD
        exact ⟨.take d⟩
    · rintro ⟨d⟩
      cases d with
      | skip next => cases next; exact .inl rfl
      | take next => exact .inr ⟨next⟩⟩

def atom (find : Lookup c ε) (ρ : Env) (ts : Stream) :
    (a : Atom) → Except ε (Ends c ρ [a] ts)
  | .char k => .ok (terminal (charTail k ts) (fun _ => char_iff k))
  | .chars text => .ok (terminal (charsTail text ts) (fun _ => chars_iff text))
  | .word text => .ok (terminal (wordTail text ts) (fun _ => word_iff text))
  | .noLT => .ok (terminal (if sameLine ts then some ts else none) (fun _ => noLT_iff))
  | .look b alts =>
    .ok (terminal (if alts.any (fun a => ahead a ts) = b then some ts else none)
      (fun _ => look_iff b alts))
  | .call nt args => call find ρ nt args ts
  | .token nt args => token find ρ nt args ts
  | .opt a => do return optional (← atom find ρ ts a)

end Ecma262.Grammar.Chart.Body
