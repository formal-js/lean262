import Ecma262.Runtime.SourceAgreement.Localization.Statements.Prefix
import Ecma262.Runtime.SourceAgreement.Blocks.Source
import Checks.ASIExamples

namespace Checks.SourceAgreement
open Ecma262 Grammar ASI Runtime.SourceAgreement SourceCode Runtime.SourceRejection

def points (input : String) : Grammar.Source :=
  input.toList.map fun c => ⟨c.val.toNat,by have := c.valid;omega⟩

/-- Annex B and ordinary script cases with repeated contextual keywords,
shared expression prefixes, line breaks, invalid and valid escapes,
destructuring, class elements and dangling else. -/
def scripts : List String := [
    "a => a => a",
    "(a)=>a",
    "async(a)=>a",
    "async(a)",
    "async\n(a)",
    "async async=>async",
    "async x=>await x",
    "async(await)=>0",
    "(async)(a)",
    "(a=b)=>a",
    "(a,b,)=>a",
    "(a=async(x)=>x)=>a",
    "({a:b}=x)",
    "({a=1}=x)",
    "({a=1})=>a",
    "[a,b]=c",
    "[a,b]=[a,b]=c",
    "[,,]",
    "[,,,x,,]",
    "[...x,]",
    "new f()()",
    "new new f()()",
    "a?.b?.c()",
    "a?.b(c)(d)",
    "a?.b`x`",
    "(a,b)",
    "({a})",
    "a\n[b]",
    "let\n[x]=y",
    "let\n{x}=y",
    "let\nlet",
    "let x=0;let x=0;",
    "let\nof",
    "for(let of of+x);",
    "for(using of of+x);",
    "for(async of of+x);",
    "for(async of =>0;;);",
    "for(let in x);",
    "for(let[i] in x);",
    "using using=1",
    "using\nx",
    "let async=async function(){}",
    "class X{static;static x;static(){}}",
    "class X{static\nx;}",
    "class X{get x(){}set x(a){}}",
    "class X{static static(){}}",
    "class X{async\nx(){}}",
    "class X{async *x(){}}",
    "class X{static{}}",
    "function *f(){yield* x}",
    "function *f(){yield\n*x}",
    "function *f(){yield yield x}",
    "if(x)if(y);else;",
    "if(x)if(y)function f(){}else;",
    "if(x){}else function f(){}",
    "for(var a=0 in x);",
    "a: function f(){}",
    "\"\\0\"",
    "\"\\08\"",
    "\"\\007\"",
    "\"\\477\"",
    "`\\x0`",
    "`\\u{1fffff}`",
    "`\\u{0X}`",
    "`\\0`",
    "`\\00`",
    "`a\r\nb`",
    "0.1",
    "0e+1",
    "00",
    "08",
    "080.1",
    "09e1",
    "00.1",
    "0b1_1n",
    "18_0n",
    "0x0n",
    "\"use strict\";08",
    "\\u006c\\u0065\\u0074 x;",
    "\"\\x61\";",
    "/[/]/i",
    "/\\//g",
    "/a/u"]

/-- Module cases exercise further alternatives for default exports,
await, resource management, for-await-of and async arrows. -/
def modules : List String := [
    "export default async function f(){}",
    "export default async\nfunction f(){}",
    "export default async(a)=>a",
    "export default function(){}",
    "export default class extends B{}",
    "import x from 'x' with {type:'json'};",
    "import {x as x} from 'x';",
    "import('x');",
    "import.meta",
    "await using a=b;",
    "await using[x]",
    "await using;",
    "await using using=x",
    "await\nusing x=y",
    "for(await using x of y);",
    "for await(await using x of y);",
    "for await(using of of +x);",
    "for await(async of of+x);",
    "for await (let of of+x);",
    "async(a=await x)=>0",
    "async({get x(){}})=>0",
    "(await)=>0",
    "async(await)=>0",
    "let\n{x}=y",
    "let\n[x]=y",
    "using\nof",
    "await (async()=>1)()",
    "async function* f(){yield await x;}",
    "export default (await import('x')).default",
    "export default class {static{};}",
    "function f(){return async()=>await x;}"]

def Unique (entry : Entry) (features : Features) (inputs : List String) :=
  ∀ s ∈ inputs, ¬ Ambiguous entry features (points s)

/-- The search is run on demand. It returns either the universal proof
for this corpus or a counterexample consisting of one source and two
distinct fully refined shapes. The latter would require checking whether
the differing shapes affect any static semantics. -/
inductive Review (entry : Entry) (features : Features) (inputs : List String) where
  | passed (all : Unique entry features inputs)
  | found (s : String) (member : s ∈ inputs) (witness : Ambiguous entry features (points s))

def review (fuel : Nat) (entry : Entry) (features : Features) : (xs : List String) → Review entry features xs
  | [] => .passed (by simp [Unique])
  | s :: xs =>
    match (classify entry features (points s) fuel).decideAmbiguity with
    | .isTrue witness => .found s (.head _) witness
    | .isFalse no =>
      match review fuel entry features xs with
      | .passed all => .passed (by
          intro t m
          rcases List.mem_cons.mp m with rfl|h
          · exact no
          · exact all t h)
      | .found t member witness => .found t (.tail _ member) witness

theorem Unique.agreement (ok : Unique entry features xs) :
    ∀ s ∈ xs, Agreement entry features (points s) :=
  fun s m => unambiguous (ok s m)

def result (fuel : Nat := 200000) : Except String (PLift
    (Unique .script {annexB := true} scripts ∧ Unique .module {} modules)) :=
  match review fuel .script {annexB := true} scripts with
  | .found s _ _ => .error s
  | .passed a =>
    match review fuel .module {} modules with
    | .found s _ _ => .error s
    | .passed b => .ok ⟨a,b⟩

theorem count : scripts.length + modules.length = 114 := by decide

/-- On this source, different ordinary check results would force
a distinct parse structure, even after deleting virtual semicolons. -/
theorem quotient_shape (h : Text {} .Script [] [97,10,47,114,47,103] tree) :
    shape tree = shape (root ASIExamples.quotientScript) ↔
      tree = restoreSpans [false,false,false,false,false,true] (root ASIExamples.quotientScript) := by
  simpa only [shape_restored] using shape_iff rfl h ASIExamples.Source.quotientSource.text

def nested (depth count : Nat) : Grammar.Source :=
  List.replicate depth 123 ++ List.replicate count 59 ++ List.replicate depth 125

theorem nested_alphabet (depth count : Nat) : Blocks.Within (nested depth count) := by
  intro p m
  simp only [nested,List.mem_append,List.mem_replicate] at m
  rcases m with (⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩ <;> decide

theorem nested_agreement (depth count : Nat) (entry : Entry) (features : Features) :
    Agreement entry features (nested depth count) :=
  Blocks.source_agreement entry features (nested_alphabet depth count)

theorem nested_unique {depth count : Nat} {entry : Entry} {features : Features}
    (a : Parsed entry features (nested depth count) t)
    (b : Parsed entry features (nested depth count) u) : t = u :=
  Blocks.source_unique (nested_alphabet depth count) a.text b.text

theorem mixed_trivia (entry : Entry) (features : Features) :
    Agreement entry features [65279,123,160,59,13,10,123,8232,125,8233,125] := by
  apply Blocks.source_agreement
  intro p m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem empty_module (features : Features) :
    ∃ t, Parsed .module features [] t ∧ ∀ u, Parsed .module features [] u → u = t := by
  let p : Parse (Entry.module.config features) .Module [] [] :=
    .call (part := []) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) (.skip .done) rfl .done
  have got : Parsed .module features [] (root p) :=
    .parsed (.eof (.inl rfl)) p .finish ⟨.unchanged,rfl⟩
  exact ⟨_,got,fun u h => Blocks.source_unique (by simp [Blocks.Within]) h.text got.text⟩
open Localization

theorem every_script_balanced (d : Parse c .Script [] tokens) (n : Nat) :
    Parens.walk n tokens = some n := by
  have h : Derivation c (productions c) (fun _ => false) [.call .Script []] (tokens ++ []) [] := by
    simpa using d
  exact Parens.balanced rfl h n

/-- The unmatched parentheses in the string token and the regexp token
do not contribute to the depth, even when they point in opposite directions. -/
theorem embedded_delimiters :
    Parens.walk 0 [⟨[40],false,[]⟩,⟨[34,41,34],false,[]⟩,⟨[44],false,[]⟩,
      ⟨[47,92,40,47],false,[]⟩,⟨[41],false,[]⟩] = some 0 := by decide

theorem unmatched_close (c : Config) (rest : Grammar.Stream) :
    ¬ Nonempty (Parse c .Module [] (⟨[41],false,[]⟩ :: rest)) := by
  rintro ⟨d⟩
  have h := Parens.balanced (nt := .Module) (part := ⟨[41],false,[]⟩ :: rest)
    (rest := []) (ρ := fun _ => false) (args := []) (c := c) rfl (by simpa using d) 0
  contradiction

theorem no_await_using_fork (c : Config) (ts : Grammar.Stream) :
    ¬ Fork c .AwaitUsingDeclarationHead [] ts :=
  fun fork => fork_iff.mp fork (Tail.unique (awaitUsing c ts []) ⟨[],[],by simp⟩)

theorem alternatives_must_diverge (bad : Ambiguous entry f src) :
    ∃ gs original tokens marks,
      Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (PrimaryFork (entry.config f) entry.goal [] original tokens marks ∨
        OperandFork (entry.config f) tokens) := by
  obtain ⟨gs,os,ts,ms,lex,h,_⟩ := ambiguity bad
  exact ⟨gs,os,ts,ms,lex,h.imp_right SupplementalFork.operand⟩

theorem syntax_count : Localization.symbols.length = 202 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem direct_candidates (c : Config) : (candidates c).length = 149 := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

theorem fixed_grammar_slots :
    (possible {} .AwaitUsingDeclarationHead = false ∧
     possible {} .ParenthesizedExpression = false ∧
     possible {} .ArrowFormalParameters = false ∧
     possible {} .BlockStatement = false) := by decide

theorem split_requires_width :
    (canSplit {} .BreakStatement = false ∧
     canSplit {} .LabelledStatement = false ∧
     canSplit {} .VariableStatement = false ∧
     canSplit {} .LexicalDeclaration = false) := by decide

/-- This covers infinitely many equivalent spellings of an escaped
small "a", including any number of leading hexadecimal zeroes. -/
theorem escape_padding (c : Config) (n : Nat) :
    UniqueGoal c .IdentifierName [] (input ([92,117,123] ++ List.replicate n 48 ++ [54,49,125])) := by
  exact fun p q => Classical.byContradiction fun ne =>
    Lexical.Unique.noFork (Lexical.identifier c) _ ⟨p,q,ne⟩

theorem private_name (c : Config) (ts : Grammar.Stream) :
    ¬ Fork c .PrivateIdentifier [] ts :=
  Lexical.Unique.noFork (Lexical.privateIdentifier c) ts

theorem regex_lexical_tree (c : Config) (body flags : Grammar.Source)
    (p q : Parse c .RegularExpressionLiteral [] (input (47 :: body ++ 47 :: flags))) :
    root p = root q :=
  Classical.byContradiction fun ne => Lexical.Unique.noFork (Lexical.Regexp.literal c) _ ⟨p,q,ne⟩

theorem unique_number (c : Config) (ps : Grammar.Source)
    (p q : Parse c .NumericLiteral [] (input ps)) : root p = root q :=
  Classical.byContradiction fun ne => Numerals.numeric c ps ⟨p,q,ne⟩

/-- The non-octal leading-zero production has a unique lexical tree
even where an independent early error disallows the spelling. -/
theorem non_octal_eight (c : Config) :
    ∃ p : Parse c .NumericLiteral [] (input [48,56]),
      ∀ q : Parse c .NumericLiteral [] (input [48,56]), root p = root q := by
  have parse : Parse c .NumericLiteral [] (input [48,56]) :=
    .call (part := input [48,56]) (ts := []) (.head _) (by simp)
      (.call (part := input [48,56]) (ts := []) (.tail _ (.tail _ (.head _))) (by simp)
        (.call (part := input [48,56]) (ts := []) (.tail _ (.tail _ (.head _))) (by simp)
          (.call (part := input [48,56]) (ts := []) (.head _) (by simp)
            (.chars (ps := [48]) rfl (.skip
              (.call (part := input [56]) (ts := []) (.head _) (by simp)
                (.chars (ps := [56]) rfl .done) rfl .done))) rfl .done)
          rfl (.skip .done)) rfl .done) rfl .done
  exact ⟨parse,unique_number c [48,56] parse⟩

/-- A template chunk containing a truncated hex escape. Whether an
enclosing untagged template is an early error is a separate question. -/
theorem invalid_hex (c : Config) :
    ∃ p : Parse c .NoSubstitutionTemplate [] (input [96,92,120,96]),
      ∀ q : Parse c .NoSubstitutionTemplate [] (input [96,92,120,96]), root p = root q := by
  have parse : Parse c .NoSubstitutionTemplate [] (input [96,92,120,96]) :=
    .call (part := input [96,92,120,96]) (ts := []) (.head _) (by simp)
      (.chars (ps := [96]) rfl (.take
        (.call (part := input [92,120]) (ts := input [96]) (.head _) (by simp)
          (.call (part := input [92,120]) (ts := input [96]) (.tail _ (.tail _ (.head _))) (by simp)
            (.chars (ps := [92]) rfl
              (.call (part := input [120]) (ts := input [96]) (.tail _ (.tail _ (.head _))) (by simp)
                (.chars (ps := [120]) rfl (.look rfl .done)) rfl .done)) rfl (.skip .done))
          rfl (.chars (ps := [96]) rfl .done)))) rfl .done
  exact ⟨parse,tokenUnique c (by simp [TokenCategory]) [96,92,120,96] parse⟩

theorem valid_excludes_malformed (c : Config) (source : List Nat)
    (part₁ suffix₁ part₂ suffix₂ : List Nat) (a : source = part₁ ++ suffix₁)
    (b : source = part₂ ++ suffix₂)
    (good : Quoted.Hit c .TemplateEscapeSequence part₁ suffix₁ xs)
    (bad : Quoted.Hit c .NotEscapeSequence part₂ suffix₂ ys) : False :=
  Quoted.excluded good bad (a.symm.trans b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
/-- The finite candidate table comes from projected rule bodies. The
counter differs from the proof search depth used by the executable
parser. No input or derivation length is bounded here. -/
theorem restricted_sites :
    (Layouts.possibleSites {} 2).length = 120 ∧
    (Layouts.possibleSites {annexB := true} 2).length = 120 ∧
    (Layouts.possibleSites {strict := true, moduleGoal := true} 2).length = 120 :=
  by decide +kernel


open Localization.Nesting

/-- A comma exposed at the start depth of an assignment expression
would contradict the grammar certificate. -/
theorem assignment_comma (p : Licensed c .AssignmentExpression env ts rest xs)
    (eq : ts = left ++ comma :: right) (mark : comma.text.map Fin.val = [44]) :
    0 < depth left := by
  have h := (summary p rfl).lower _ _ _ eq
  have level : (stamp comma).2 = 1 := by rw [stamp,mark];rfl
  rw [level] at h
  change (2 : Int) ≤ _ at h
  omega

theorem expression_split (p : Licensed c .Expression env ts rest xs)
    (q : Licensed c .Expression env ts next ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Nesting.unique rfl rfl p q

theorem exponentiation_split (p : Licensed c .ExponentiationExpression env ts rest xs)
    (q : Licensed c .ExponentiationExpression env ts next ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Nesting.unique rfl rfl p q

theorem equality_split (p : Licensed c .EqualityExpression env ts rest xs)
    (q : Licensed c .EqualityExpression env ts next ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Nesting.unique rfl rfl p q

theorem template_depth (head middle tail : Token)
    (a : head.text.map Fin.val = [96,123,36,123])
    (b : middle.text.map Fin.val = [125,41,44,36,123])
    (d : tail.text.map Fin.val = [125,40,96]) :
    depth [head,middle] = 1 ∧ depth [head,middle,tail] = 0 := by
  simp only [depth,List.map_cons,List.map_nil,stamp,a,b,d]
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem remaining_sites :
    (remaining {} 2).length = 102 ∧
    (remaining {annexB := true} 2).length = 102 ∧
    (remaining {strict := true, moduleGoal := true} 2).length = 102 :=
  by decide +kernel


open Localization.Categories

theorem reserved_exclusion (h : Licensed c .Identifier env [t] rest xs)
    (e : t.text.map Fin.val = [97,119,97,105,116]) : False := by
  obtain ⟨_,eq,h⟩ := Categories.identifier h
  cases eq
  rw [e] at h
  contradiction

theorem literal_start (p : Parse c .NumericLiteral [] (input ps)) :
    kind (ps.map Fin.val) = .number :=
  List.mem_singleton.mp (Categories.member (by simp [TokenCategory]) p)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
theorem open_sites :
    (sites {} 2 2).length = 77 ∧
    (sites {annexB := true} 2 2).length = 77 ∧
    (sites {strict := true, moduleGoal := true} 2 2).length = 77 :=
  by decide +kernel



theorem expression_cannot_end_comma (p : Licensed c .Expression env (ts ++ [t]) rest xs)
    (comma : t.text.map Fin.val = [44]) : False := by
  have bad := (Comma.covered rfl p).last t ts rfl (beq_iff_eq.mpr comma)
  contradiction

theorem property_boundaries (p : Licensed c .ClassElementName env a rest xs)
    (q : Licensed c .ClassElementName env b tail ys) (eq : a ++ left = b ++ right) :
    a = b := by
  have left' := Enclosure.intact (n := 2) p rfl rfl
  have right' := Enclosure.intact (n := 2) q rfl rfl
  exact left'.unique right' (Nesting.summary p rfl).balance (Nesting.summary q rfl).balance eq

theorem binding_boundaries (p : Licensed c .BindingPattern env a rest xs)
    (q : Licensed c .BindingPattern env b tail ys) (eq : left ++ a = right ++ b) :
    a = b := by
  have left' := Enclosure.intact (n := 1) p rfl rfl
  have right' := Enclosure.intact (n := 1) q rfl rfl
  exact left'.tail right' (Nesting.summary p rfl).balance (Nesting.summary q rfl).balance eq

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem enclosure_sites :
    (Enclosure.sites {} 2 2 2).length = 66 ∧
    (Enclosure.sites {annexB := true} 2 2 2).length = 66 ∧
    (Enclosure.sites {strict := true, moduleGoal := true} 2 2 2).length = 66 :=
  by decide +kernel


theorem arrow_body_unique (p : Licensed c .ConciseBody env ts rest xs)
    (q : Licensed c .ConciseBody env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Residual.ordinaryArrowBody c 0 0 0) rfl p q

theorem labelled_item_unique (p : Licensed c .LabelledItem env ts rest xs)
    (q : Licensed c .LabelledItem env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Residual.labelled c 0 0 0) rfl p q

theorem coalesce_head_unique (p : Licensed c .CoalesceExpressionHead env ts rest xs)
    (q : Licensed c .CoalesceExpressionHead env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Residual.markerSound (n := 0) (m := 0) (d := 0) rfl) rfl p q

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem residual_sites :
    (Residual.filtered {} 2 2 2).length = 58 ∧
    (Residual.filtered {annexB := true} 2 2 2).length = 58 ∧
    (Residual.filtered {strict := true, moduleGoal := true} 2 2 2).length = 58 :=
  by decide +kernel


theorem array_layout (p : Licensed c .ArrayLiteral env ts rest xs)
    (q : Licensed c .ArrayLiteral env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Holes.arrayLiteral c 0 0 0) rfl p q

theorem import_layout (p : Licensed c .ImportCall env ts rest xs)
    (q : Licensed c .ImportCall env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Holes.importCall c 0 0 0) rfl p q

theorem assignment_list_layout (p : Licensed c .AssignmentElementList env ts rest xs)
    (q : Licensed c .AssignmentElementList env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Holes.selectedSound (n := 0) (m := 0) (d := 0) rfl) rfl p q

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem elision_sites :
    (Holes.filtered {} 2 2 2).length = 52 ∧
    (Holes.filtered {annexB := true} 2 2 2).length = 52 ∧
    (Holes.filtered {strict := true, moduleGoal := true} 2 2 2).length = 52 :=
  by decide +kernel


theorem assignment_starts (p : Licensed c .AssignmentExpression env (t :: ts) rest xs) :
    t.text.map Fin.val ≠ [46,46,46] ∧ t.text.map Fin.val ≠ [42] := by
  have no := Spread.excluded p rfl
  exact ⟨fun h => no (.inl h),fun h => no (.inr h)⟩

theorem element_layout (p : Licensed c .ElementList env ts rest xs)
    (q : Licensed c .ElementList env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Spread.elementList c 0 0 0) rfl p q

theorem array_assignment_layout (p : Licensed c .ArrayAssignmentPattern env ts rest xs)
    (q : Licensed c .ArrayAssignmentPattern env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Spread.arrayAssignment c 0 0 0) rfl p q

theorem formal_parameter_layout (p : Licensed c .FormalParameters env ts rest xs)
    (q : Licensed c .FormalParameters env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Spread.formalParameters c 0 0 0) rfl p q

theorem cover_layout (p : Licensed c .CoverParenthesizedExpressionAndArrowParameterList env ts rest xs)
    (q : Licensed c .CoverParenthesizedExpressionAndArrowParameterList env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Spread.Cover.parenthesized c 0 0 0) rfl p q

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem spread_sites :
    (Spread.casesLeft {} 2 2 2).length = 43 ∧
    (Spread.casesLeft {annexB := true} 2 2 2).length = 43 ∧
    (Spread.casesLeft {strict := true, moduleGoal := true} 2 2 2).length = 43 :=
  by decide +kernel


theorem native_excluded (c : Config) (n m d : Nat) :
    NT.NativeFunction ∉ Reachable.active c n m d := by
  intro member
  have no := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2).1).1
  contradiction

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem active_sites :
    (Reachable.active {} 2 2 2).length = 42 ∧
    (Reachable.active {annexB := true} 2 2 2).length = 42 ∧
    (Reachable.active {strict := true, moduleGoal := true} 2 2 2).length = 42 :=
  by decide +kernel


theorem conditional_layout (p : Licensed c .ConditionalExpression env ts rest xs)
    (q : Licensed c .ConditionalExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Counter.conditional c 0 0 0) rfl p q

theorem template_substitution_layout (p : Licensed c .SubstitutionTemplate env ts rest xs)
    (q : Licensed c .SubstitutionTemplate env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Counter.substitution c 0 0 0) rfl p q

theorem template_list_layout (p : Licensed c .TemplateMiddleList env ts rest xs)
    (q : Licensed c .TemplateMiddleList env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Counter.middleList c 0 0 0) rfl p q

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem counter_sites :
    (Counter.active {} 2 2 2).length = 39 ∧
    (Counter.active {annexB := true} 2 2 2).length = 39 ∧
    (Counter.active {strict := true, moduleGoal := true} 2 2 2).length = 39 :=
  by decide +kernel

theorem class_tail_layout (p : Licensed c .ClassTail env ts rest xs)
    (q : Licensed c .ClassTail env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Paths.classTail c 0 0 0) rfl p q

theorem async_arrow_function_layout (p : Licensed c .AsyncArrowFunction env ts rest xs)
    (q : Licensed c .AsyncArrowFunction env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Paths.asyncArrow c 0 0 0) rfl p q

theorem assignment_property_layout (p : Licensed c .AssignmentProperty env ts rest xs)
    (q : Licensed c .AssignmentProperty env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Paths.assignmentProperty c 0 0 0) rfl p q

theorem primary_expression_layout (p : Licensed c .PrimaryExpression env ts rest xs)
    (q : Licensed c .PrimaryExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Paths.primaryExpression c 0 0 0) rfl p q

theorem binding_property_layout (p : Licensed c .BindingProperty env ts rest xs)
    (q : Licensed c .BindingProperty env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Paths.bindingProperty c 0 0 0) rfl p q

theorem method_definition_layout (p : Licensed c .MethodDefinition env ts rest xs)
    (q : Licensed c .MethodDefinition env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Paths.methodDefinition c 0 0 0) rfl p q

theorem class_element_layout (p : Licensed c .ClassElement env ts rest xs)
    (q : Licensed c .ClassElement env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Paths.classElement c 0 0 0) rfl p q

theorem import_clause_layout (p : Licensed c .ImportClause env ts rest xs)
    (q : Licensed c .ImportClause env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Paths.importClause c 0 0 0) rfl p q

theorem property_definition_layout (p : Licensed c .PropertyDefinition env ts rest xs)
    (q : Licensed c .PropertyDefinition env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Paths.propertyDefinition c 0 0 0) rfl p q

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem paths_sites :
    (Paths.active {} 2 2 2).length = 30 ∧
    (Paths.active {annexB := true} 2 2 2).length = 30 ∧
    (Paths.active {strict := true, moduleGoal := true} 2 2 2).length = 30 :=
  by decide +kernel

theorem do_while_layout (p : Licensed c .DoWhileStatement env ts rest xs)
    (q : Licensed c .DoWhileStatement env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Sections.doWhile c 0 0 0) rfl p q

theorem try_statement_layout (p : Licensed c .TryStatement env ts rest xs)
    (q : Licensed c .TryStatement env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Sections.tryStatement c 0 0 0) rfl p q

theorem import_declaration_layout (p : Licensed c .ImportDeclaration env ts rest xs)
    (q : Licensed c .ImportDeclaration env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Sections.importDeclaration c 0 0 0) rfl p q

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem sections_sites :
    (Sections.active {} 2 2 2).length = 27 ∧
    (Sections.active {annexB := true} 2 2 2).length = 27 ∧
    (Sections.active {strict := true, moduleGoal := true} 2 2 2).length = 27 :=
  by decide +kernel

theorem update_expression_layout (p : Licensed c .UpdateExpression env ts rest xs)
    (q : Licensed c .UpdateExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Prefixes.updateExpression c 0 0 0) rfl p q

theorem unary_expression_layout (p : Licensed c .UnaryExpression env ts rest xs)
    (q : Licensed c .UnaryExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Prefixes.unaryExpression c 0 0 0) rfl p q

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem prefixes_sites :
    (Prefixes.active {} 2 2 2).length = 25 ∧
    (Prefixes.active {annexB := true} 2 2 2).length = 25 ∧
    (Prefixes.active {strict := true, moduleGoal := true} 2 2 2).length = 25 :=
  by decide +kernel

theorem optional_chain_layout (p : Licensed c .OptionalChain env ts rest xs)
    (q : Licensed c .OptionalChain env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Chains.optionalChain c 0 0 0) rfl p q

theorem member_expression_layout (p : Licensed c .MemberExpression env ts rest xs)
    (q : Licensed c .MemberExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Chains.memberExpression c 0 0 0) rfl p q

theorem new_expression_layout (p : Licensed c .NewExpression env ts rest xs)
    (q : Licensed c .NewExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Chains.newExpression c 0 0 0) rfl p q

theorem call_expression_layout (p : Licensed c .CallExpression env ts rest xs)
    (q : Licensed c .CallExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Chains.callExpression c 0 0 0) rfl p q

theorem optional_expression_layout (p : Licensed c .OptionalExpression env ts rest xs)
    (q : Licensed c .OptionalExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Chains.optionalExpression c 0 0 0) rfl p q

theorem left_hand_side_layout (p : Licensed c .LeftHandSideExpression env ts rest xs)
    (q : Licensed c .LeftHandSideExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Chains.leftHandSideExpression c 0 0 0) rfl p q

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem chains_sites :
    (Chains.active {} 2 2 2).length = 19 ∧
    (Chains.active {annexB := true} 2 2 2).length = 19 ∧
    (Chains.active {strict := true, moduleGoal := true} 2 2 2).length = 19 :=
  by decide +kernel

theorem multiplicative_layout (p : Licensed c .MultiplicativeExpression env ts rest xs)
    (q : Licensed c .MultiplicativeExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Operators.multiplicativeExpression c 0 0 0) rfl p q

theorem additive_layout (p : Licensed c .AdditiveExpression env ts rest xs)
    (q : Licensed c .AdditiveExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Operators.additiveExpression c 0 0 0) rfl p q

theorem relational_layout (p : Licensed c .RelationalExpression env ts rest xs)
    (q : Licensed c .RelationalExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Operators.relationalExpression c 0 0 0) rfl p q

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem operators_sites :
    (Arithmetic.active {} 2 2 2).length = 16 ∧
    (Arithmetic.active {annexB := true} 2 2 2).length = 16 ∧
    (Arithmetic.active {strict := true, moduleGoal := true} 2 2 2).length = 16 :=
  by decide +kernel

theorem assignment_expression_layout (p : Licensed c .AssignmentExpression env ts rest xs)
    (q : Licensed c .AssignmentExpression env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
  Residual.equal_layout (Operators.Select.assignmentExpression c 0 0 0) rfl p q

theorem assignment_sites (c : Config) :
    (Operators.Select.active c 2 2 2).length = 15 := by rw [Operators.Select.generated]; rfl

def controls : List String := [
  "if(x)if(y);else;else;",
  "if(x)function f(){}else function g(){}",
  "do if(x) try{}catch{}finally{} while (y);",
  "a: while(x)if(y)break a;else continue;",
  "for(;;)try{}catch{}finally{};",
  "if(x)try{}catch{}else try{}finally{}",
  "switch(x){case a?b:c:obj.case;default:obj?.default;case d:}",
  "switch(x){case a:switch(y){case b:;default:;}case c:;}",
  "switch(x){case a:default:case b:}",
  "let x;label:;async function g(){}"]

def controlReview (fuel : Nat := 200000) :=
  controls.filter fun s =>
    match classify .script { annexB := true } (points s) fuel with
    | .unique .. => false
    | _ => true

theorem control_sites (h : nt ∈ [NT.Statement,.IfStatement,.StatementList,.ModuleItemList,
    .CaseClause,.CaseClauses,.CaseBlock]) : ¬Reachable.Diverges c tokens nt := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Statements.Dispatch.stable.excludes
  · exact Statements.ifStable.excludes
  · exact Statements.statementList.excludes
  · exact Statements.moduleList.excludes
  · exact Statements.caseClause.excludes
  · exact Statements.Switch.caseClauses.excludes
  · exact Statements.Switch.caseBlock.excludes

theorem short_try_boundary (a : Statements.Boundary n (t :: tail))
    (h : t.text.map Fin.val = [102,105,110,97,108,108,121]) :
    (t :: tail).length = n :=
  a.resolve_right fun p => p.2 _ _ rfl h

end Checks.SourceAgreement
