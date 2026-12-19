module

public import Ecma262.Runtime.JSONStringProof.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSON.Formatting
open Recursion Records

variable {δ : Dispatch} {r : Realm} {h h' : Heap} {f : Frame} {k : JSString}

def member (f : Frame) (k v : JSString) : Units :=
  quotedUnits k ++ (if f.state.gap.val = [] then [58] else [58,32]) ++ v.val

/-- Omission and null substitution are distinct. The property name is
quoted only for included object fields. -/
def Appended (f : Frame) (k : JSString) (out : Text) (next : Frame) : Prop :=
  match f.remaining with
  | .array .. => next = {f with reversed := out.getD (lit "null") :: f.reversed}
  | .object .. =>
    match out with
    | none => next = f
    | some v => ∃ entry : JSString, entry.val = member f k v ∧
      next = {f with reversed := entry :: f.reversed}

theorem append_iff {next : Frame} :
    Runs δ h (appendMember f k out) h' (.ok next) ↔ h' = h ∧ Appended f k out next := by
  unfold appendMember Appended
  cases f.remaining with
  | array =>
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done
  | object =>
    cases out with
    | none =>
      constructor
      · intro run; cases run; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; exact .done
    | some v =>
      constructor
      · intro run
        obtain ⟨_,name,quote,rest⟩ := bind_ok.mp run
        obtain ⟨rfl,spell⟩ := Quote.runs_iff.mp quote
        obtain ⟨_,entry,build,done⟩ := bind_ok.mp rest
        obtain ⟨rfl,_,eq⟩ := Quote.build_iff.mp build
        cases done; cases eq
        exact ⟨rfl,_,by simp [member,spell],rfl⟩
      · rintro ⟨rfl,entry,units,rfl⟩
        have small := entry.property
        rw [units,member,List.length_append,List.length_append] at small
        let name : JSString := ⟨quotedUnits k,by omega⟩
        refine Runs.bind_normal (a := name) (h' := h') (Quote.runs_iff.mpr ⟨rfl,rfl⟩) ?_
        refine Runs.bind_normal (a := entry) ?_ .done
        apply Quote.build_iff.mpr
        refine ⟨rfl,?_,?_⟩
        · simpa [name,Nat.add_assoc] using small
        · exact congrArg Except.ok (Subtype.ext (by simpa [member,name] using units))

def contents (f : Frame) := f.reversed.reverse

theorem ordered (ok : Appended f k out next) :
    contents next = contents f ++
      (match f.remaining with
      | .array .. => [out.getD (lit "null")]
      | .object .. => match out with
        | none => []
        | some _ => next.reversed.take 1) := by
  unfold Appended at ok
  cases eq : f.remaining with
  | array =>
    simp only [eq] at ok
    subst next; simp [contents]
  | object =>
    rw [eq] at ok
    cases out with
    | none => subst next; simp
    | some => obtain ⟨_,_,rfl⟩ := ok; simp [contents]

def product (f : Frame) (left right : Unit16) : Units :=
  let partials := (contents f).map Subtype.val
  if partials = [] then [left,right]
  else if f.state.gap.val = [] then
    [left] ++ List.intercalate [44] partials ++ [right]
  else
    [left,10] ++ f.state.indent.val ++
      List.intercalate ([44,10] ++ f.state.indent.val) partials ++
      [10] ++ f.stepBack.val ++ [right]

theorem products (f : Frame) :
    frameUnits f = match f.remaining with
      | .array .. => product f 91 93
      | .object .. => product f 123 125 := by
  unfold frameUnits
  cases f.remaining <;> by_cases gap : f.state.gap.val = [] <;>
    cases empty : f.reversed <;>
    simp [product,contents,gap,empty,List.append_assoc]

def Finished : Remaining → Prop
  | .object keys => keys = []
  | .array i len => len ≤ i

theorem finish (r : Realm) (done : Finished f.remaining) :
    choose r (.next f) = (do return .go (.deliver (some (← buildString (frameUnits f))))) := by
  rw [choose]
  cases eq : f.remaining with
  | object keys =>
    rw [eq] at done
    change keys = [] at done
    subst keys; rfl
  | array i len =>
    rw [eq] at done
    change len ≤ i at done
    simp only [Nat.not_lt.mpr done,ite_false]

theorem finish_iff (done : Finished f.remaining) :
    Runs δ h (run r (.next f)) h' result ↔
      h' = h ∧ ∃ text : JSString, text.val = frameUnits f ∧ result = .ok (some text) := by
  have choice (x : Heap) (d : Outcome Decision) :
      Runs δ h (choose r (.next f)) x d ↔
      x = h ∧ ∃ t : JSString, t.val = frameUnits f ∧ d = .ok (.go (.deliver (some t))) := by
    rw [finish r done]
    constructor
    · intro step
      obtain ⟨_,_,build,tail⟩ := Conventions.steps_iff.mp step
      obtain ⟨rfl,_,rfl⟩ := Quote.build_iff.mp build
      cases tail; exact ⟨rfl,_,rfl,rfl⟩
    · rintro ⟨eq,t,spell,rfl⟩
      subst x
      exact .bind_normal (a := t)
        (Quote.build_iff.mpr ⟨rfl,by rw [← spell]; exact ⟨_,rfl⟩⟩) .done
  rw [run_iff]
  constructor
  · intro ev
    cases ev with
    | go step tail =>
      obtain ⟨rfl,t,spell,eq⟩ := (choice _ _).mp step
      cases eq
      cases tail with
      | answer stop => cases stop; exact ⟨rfl,t,spell,rfl⟩
      | error bad | go bad | childError bad | appendError bad | descend bad => cases bad
    | error bad | answer bad | childError bad | appendError bad | descend bad =>
      obtain ⟨_,_,_,eq⟩ := (choice _ _).mp bad
      cases eq
  · rintro ⟨eq,t,spell,rfl⟩
    subst h'
    exact .go (b := .deliver (some t)) ((choice _ _).mpr ⟨rfl,t,spell,rfl⟩) (.answer .done)


/-- Space is truncated in code units. For finite numbers, intForBits is
the mathematical truncation toward zero. Neither conversion iterates
over UTF-16 code points. -/
def gapUnits : Value → Units
  | .string s => s.val.take 10
  | .number (.inf false) => List.replicate 10 32
  | .number (.finite sign mag) =>
    List.replicate (min 10 (Number.finite sign mag).intForBits.toNat) 32
  | _ => []

theorem gap_bound (v : Value) : (gapUnits v).length ≤ 10 := by
  cases v <;> try exact Nat.zero_le _
  · simp [gapUnits]; omega
  · rename_i n
    cases n with
    | inf sign => cases sign <;> decide
    | nan => decide
    | finite => simp [gapUnits]; omega

def gap (v : Value) : JSString := ⟨gapUnits v,Nat.lt_of_le_of_lt (gap_bound v) (by decide)⟩

theorem gap_eq (r : Realm) (space : Value) :
    gapString r space = Program.bind (unboxSpace r space) (fun v => .done (gap v)) := by
  apply congrArg (Program.bind (unboxSpace r space))
  funext v
  cases v <;> try rfl
  rename_i n
  cases n with
  | inf sign => cases sign <;> rfl
  | nan => rfl
  | finite => rfl

theorem gap_iff {actual : JSString} :
    Runs δ h (gapString r space) h' (.ok actual) ↔
      ∃ v, Runs δ h (unboxSpace r space) h' (.ok v) ∧ actual.val = gapUnits v := by
  rw [gap_eq,bind_ok]
  constructor
  · rintro ⟨_,_,unbox,done⟩; cases done; exact ⟨_,unbox,rfl⟩
  · rintro ⟨v,unbox,eq⟩
    have : actual = gap v := Subtype.ext eq
    subst actual; exact ⟨_,_,unbox,.done⟩

def PrimitiveRendering (value : Value) (out : Outcome Action) : Prop :=
  match value with
  | .undefined | .symbol _ => out = .ok (.deliver none)
  | .null => out = .ok (.deliver (some (lit "null")))
  | .boolean b => out = .ok (.deliver (some (if b then lit "true" else lit "false")))
  | .string s => ∃ text : JSString, text.val = quotedUnits s ∧ out = .ok (.deliver (some text))
  | .number n =>
    if n.isFinite then ∃ text, n.ToString decimal text ∧ out = .ok (.deliver (some text))
    else out = .ok (.deliver (some (lit "null")))
  | .bigint _ => out = .error (.fault .typeError)
  | .object _ => False

private def FormatLaw (h h' : Heap) {α : Type} (op : Command α) (out : Outcome α) : Prop :=
  match op with
  | .format .. => h' = h ∧ ∃ text, out = .ok text
  | _ => True

private theorem format_law {op : Command α} {out : Outcome α}
    (step : Executes δ h op h' out) : FormatLaw h h' op out := by
  cases step <;> try exact trivial
  exact ⟨rfl,_,rfl⟩

theorem primitive_iff {s : SerializationRecord} {value : Value} (primitive : value.kind ≠ .object) :
    Runs δ h (render r s value) h' result ↔ h' = h ∧ PrimitiveRendering value result := by
  cases value with
  | object => exact False.elim (primitive rfl)
  | number n =>
    simp only [render,PrimitiveRendering]
    split
    · constructor
      · intro run
        cases run with
        | step cmd tail =>
          have law := format_law cmd
          simp only [FormatLaw] at law
          obtain ⟨rfl,⟨text,repr⟩,rfl⟩ := law
          cases tail; exact ⟨rfl,text,repr,rfl⟩
      · rintro ⟨rfl,_,repr,rfl⟩
        exact .step (.format repr) .done
    · constructor
      · intro run; cases run; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; exact .done
  | string input =>
    constructor
    · intro run
      obtain ⟨_,_,build,tail⟩ := Conventions.steps_iff.mp run
      obtain ⟨rfl,_,rfl⟩ := Quote.build_iff.mp build
      cases tail; exact ⟨rfl,_,rfl,rfl⟩
    · rintro ⟨rfl,t,spell,rfl⟩
      exact .bind_normal (a := t) (Quote.runs_iff.mpr ⟨rfl,spell⟩) .done
  | _ =>
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done

end Ecma262.Runtime.JSON.Formatting
