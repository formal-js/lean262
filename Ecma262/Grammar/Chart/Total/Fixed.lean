module

public import Ecma262.Grammar.Chart.Total.Primary

@[expose] public section

namespace Ecma262.Grammar.Chart.Total
open ASI

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}

/-- Once any primary parse has succeeded, every other successful
derivation must agree on this exact stream and insertion mask. -/
def fixed (syn : LexicalAudit.syntactic goal = true) (p : Primary c goal args src)
    (refine : Refiner c) (test : Node → Bool) (fastFuel : Nat) :
    Answer (Wanted c goal args src test) :=
  match leaf (totalTests c goal args fastFuel) refine test fastFuel
      p.data.original p.data.tokens p.data.marks with
  | .yes t ok => .yes (restoreSpans p.data.marks t) (by
      obtain ⟨_,lex⟩ := p.data.lexed
      obtain ⟨d,steps,refined,keep⟩ := ok
      exact ⟨.parsed lex d steps refined,keep⟩)
  | .no missing => .no (by
      rintro tree ⟨ok,keep⟩
      obtain ⟨_,lex⟩ := p.data.lexed
      obtain ⟨q,steps,t,ref,rfl⟩ :=
        (LexicalDeterminism.fixed_stream syn lex p.parse p.steps).mp ok
      exact missing t ⟨q,steps,ref,keep⟩)

abbrev Resolver (c : Config) (goal : NT) (args : List Argument) (src : Source) :=
  (test : Node → Bool) → Answer (Wanted c goal args src test)

/-- Try one refinement before enumerating alternatives. A miss on the
first tree says nothing about the remaining parses. -/
def resolve (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source)
    (refine : Refiner c) (fastFuel : Nat) : Resolver c goal args src :=
  match primary c goal args syn src fastFuel with
  | .error fail => fun _ => .no fun _ ok => ok.1.derivation.excludes_failure fail.down
  | .ok p =>
    match refineTree c (root p.parse) fastFuel with
    | .ok t =>
      let u := restoreSpans p.data.marks t.val
      fun test =>
        if keep : test u then .yes u (by
          obtain ⟨_,lex⟩ := p.data.lexed
          exact ⟨.parsed lex p.parse p.steps t.property,keep⟩)
        else fixed syn p refine test fastFuel
    | .error _ => fun test => fixed syn p refine test fastFuel

def unfiltered (r : Resolver c goal args src) : Answer (RefinedText c goal args src) :=
  match r (fun _ => true) with
  | .yes t ok => .yes t ok.1
  | .no missing => .no fun t parsed => missing t ⟨parsed,rfl⟩

end Ecma262.Grammar.Chart.Total
