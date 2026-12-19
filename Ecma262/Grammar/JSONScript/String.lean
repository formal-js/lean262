module

public import Ecma262.Grammar.JSONText.Strings
public import Ecma262.Grammar.StringNumeric.Grammar

@[expose] public section

namespace Ecma262.Grammar.JSONScript
namespace Quoted
open JSONText UTF16

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def points (xs : Units) : Source := (UTF16.scan xs).map Read.point

theorem points_single (u : Unit16) (xs : Units)
    (alone : ∀ v more, xs = v :: more → ¬ (lead u ∧ trail v)) :
    points (u :: xs) = single u :: points xs := by
  cases xs with
  | nil => rfl
  | cons v more => simp [points,UTF16.scan,alone v more rfl,readOne]

theorem points_ascii (u : Unit16) (xs : Units) (small : u.val < 128) :
    points (u :: xs) = single u :: points xs :=
  points_single u xs fun _ _ _ h => (by have := h.1.1; omega)

theorem points_pair (u v : Unit16) (xs : Units) (both : lead u ∧ trail v) :
    points (u :: v :: xs) = pair u v both :: points xs := by
  simp [points,UTF16.scan,both]

def prod (c : Config) (nt : NT) (ps : Source) (ns : List Node) : Node :=
  .production nt (input ps) (bindArgs c (fun _ => false) []) ns

def clean (nodes : List Node) : Prop :=
  ∀ nt, nt = .LegacyOctalEscapeSequence ∨ nt = .NonOctalDecimalEscapeSequence →
    (Node.foldChildren (fun n xs => n.symbol == some nt || xs.any id) nodes).any id = false

theorem clean_nil : clean [] := by intro _ _; rfl

theorem clean_term (ps : Source) (tail : clean ns) : clean (.terminal (input ps) :: ns) := by
  intro nt dis
  exact tail nt dis

theorem clean_prod (c : Config) (ps : Source) (nt : NT) (a : nt ≠ .LegacyOctalEscapeSequence)
    (b : nt ≠ .NonOctalDecimalEscapeSequence) (body : clean ns) (tail : clean more) :
    clean (prod c nt ps ns :: more) := by
  intro n bad
  have ne : nt ≠ n := by rcases bad with rfl | rfl <;> assumption
  simp only [prod,Node.foldChildren,Node.fold,body n bad,tail n bad,List.any_cons]
  simp [ne,Node.symbol]

/-- A witness with exactly the specified forest, insensitive to the
ambient grammar parameter assignment and the unconsumed suffix. -/
structure Build (c : Config) (atoms : List Atom) (ps : Source) (nodes : List Node) : Prop where
  parses : ∀ (ρ : Env) (rest : Stream),
    ∃ d : Derivation c (productions c) ρ atoms (input ps ++ rest) rest, d.forest = nodes
  good : clean nodes

variable {c : Config} {ps qs : Source} {nodes ns : List Node} {atoms more : List Atom}
    {nt : NT} {cond : Condition}

theorem Build.nil : Build c [] [] [] := ⟨fun _ _ => ⟨.done,rfl⟩,clean_nil⟩

theorem Build.chars (p : CodePoint) (next : Build c atoms ps nodes) :
    Build c (.chars [p.val] :: atoms) (p::ps) (.terminal (input [p]) :: nodes) := by
  refine ⟨?_,clean_term _ next.good⟩
  intro ρ rest
  obtain ⟨d,rfl⟩ := next.parses ρ rest
  exact ⟨.chars (ps := [p]) rfl d,rfl⟩

theorem Build.any (c : Config) (p : CodePoint) :
    Build c [.char .any] [p] [.terminal (input [p])] :=
  ⟨fun _ _ => ⟨.char (p := p) rfl .done,rfl⟩,clean_term _ clean_nil⟩

theorem Build.skip (next : Build c atoms ps nodes) :
    Build c (.opt a :: atoms) ps nodes := by
  refine ⟨?_,next.good⟩
  intro ρ rest
  obtain ⟨d,rfl⟩ := next.parses ρ rest
  exact ⟨.skip d,rfl⟩

theorem Build.take (next : Build c (a :: atoms) ps nodes) :
    Build c (.opt a :: atoms) ps nodes := by
  refine ⟨?_,next.good⟩
  intro ρ rest
  obtain ⟨d,rfl⟩ := next.parses ρ rest
  exact ⟨.take d,rfl⟩

structure Part (c : Config) (nt : NT) (ps : Source) (ns : List Node) : Prop where
  rule : ∃ atoms cond, Rule.mk [] atoms cond ∈ productions c nt ∧
    cond.holds c (spelling (input ps)) = true ∧ Build c atoms ps ns
  noLegacy : nt ≠ .LegacyOctalEscapeSequence
  noDecimal : nt ≠ .NonOctalDecimalEscapeSequence

theorem Part.ofRule (member : Rule.mk [] atoms cond ∈ productions c nt)
    (body : Build c atoms ps ns)
    (check : cond.holds c (spelling (input ps)) = true := by rfl)
    (a : nt ≠ .LegacyOctalEscapeSequence := by decide)
    (b : nt ≠ .NonOctalDecimalEscapeSequence := by decide) :
    Part c nt ps ns := ⟨⟨_,_,member,check,body⟩,a,b⟩

theorem Part.cons (first : Part c nt ps ns) (next : Build c more qs nodes) :
    Build c (.call nt [] :: more) (ps ++ qs) (prod c nt ps ns :: nodes) := by
  obtain ⟨⟨atoms,cond,member,ok,body⟩,a,b⟩ := first
  refine ⟨?_,clean_prod _ _ _ a b body.good next.good⟩
  intro ρ rest
  obtain ⟨d,rfl⟩ := next.parses ρ rest
  obtain ⟨sub,rfl⟩ := body.parses (bindArgs c ρ []) (input qs ++ rest)
  rw [show input (ps ++ qs) = input ps ++ input qs from List.map_append,List.append_assoc]
  exact ⟨.call (part := input ps) member (by simp) sub ok d,rfl⟩

theorem Part.only (first : Part c nt ps ns) :
    Build c [.call nt []] ps [prod c nt ps ns] := by
  simpa only [List.append_nil] using first.cons Build.nil

def evaluate (node : Node) (below : List (Option Units)) : Option Units := do
  match node with
  | .production .SingleStringCharacter .. | .production .DoubleStringCharacter .. => characterSV node
  | _ => return (← below.mapM id).flatten

def values (nodes : List Node) : Option Units := do
  return (← (Node.foldChildren evaluate nodes).mapM id).flatten

theorem values_cons (n : Node) (h : n.fold evaluate = some us) (tail : values nodes = some vs) :
    values (n :: nodes) = some (us ++ vs) := by
  unfold values at *
  obtain ⟨xs,ok,e⟩ := Option.bind_eq_some_iff.mp tail
  cases e
  simp [Node.foldChildren,h,List.mapM_cons,ok]

abbrev character (c : Config) (ps : Source) (v : Units) : Prop :=
  ∃ ns, Part c .DoubleStringCharacter ps ns ∧
    (prod c .DoubleStringCharacter ps ns).fold evaluate = some v

theorem raw (c : Config) (p : CodePoint) (ok : 32 ≤ p.val ∧ p.val ≠ 34 ∧ p.val ≠ 92) :
    character c [p] (encode p) := by
  have value : asPoint p.val = some p := by simp [asPoint,p.isLt]
  have src : Part c .SourceCharacter [p] [.terminal (input [p])] :=
    .ofRule (atoms := [.char .any]) (cond := .always) (by exact .head _) (Build.any c p)
  by_cases ls : p.val = 8232
  · refine ⟨[.terminal (input [p])],Part.ofRule (atoms := [.chars [8232]]) (cond := .always)
        (by exact .tail _ (.head _)) ?_,?_⟩
    · exact (show Build c [.chars [8232]] [p] [.terminal (input [p])] from
        by rw [← ls]; exact .chars p .nil)
    · change (do return UTF16.encode (← asPoint p.val)) = some (encode p)
      rw [value]; rfl
  by_cases ps : p.val = 8233
  · refine ⟨[.terminal (input [p])],Part.ofRule (atoms := [.chars [8233]]) (cond := .always)
        (by exact .tail _ (.tail _ (.head _))) ?_,?_⟩
    · exact (show Build c [.chars [8233]] [p] [.terminal (input [p])] from
        by rw [← ps]; exact .chars p .nil)
    · change (do return UTF16.encode (← asPoint p.val)) = some (encode p)
      rw [value]; rfl
  refine ⟨_,Part.ofRule (atoms := [.call .SourceCharacter []])
    (cond := .exclude ([[34]] ++ [[92]] ++ [[10],[13],[8232],[8233]]))
    (by exact .head _) src.only ?_,?_⟩
  · simp [Condition.holds,StringNumeric.spell_input,ls,ps,ok]
    omega
  · change (do return UTF16.encode (← asPoint p.val)) = some (encode p)
    rw [value]; rfl

theorem escaped (first : Part c nt ps ns)
    (member : Rule.mk [] [.call nt []] .always ∈ rulesEscapeSequence)
    (val : escapeSV (prod c .EscapeSequence ps [prod c nt ps ns]) = some us) :
    character c (92 :: ps) us := by
  have esc : Part c .EscapeSequence ps [prod c nt ps ns] :=
    .ofRule member first.only
  refine ⟨_,Part.ofRule (atoms := [.chars [92],.call .EscapeSequence []]) (cond := .always)
    (by exact .tail _ (.tail _ (.tail _ (.head _)))) (.chars 92 esc.only),val⟩

theorem short_escape (c : Config) (ok : Short v) (val : characterEscape v.val = u.val) :
    character c [92,single v] [u] := by
  have sub : ∃ ns, Part c .CharacterEscapeSequence [single v] ns := by
    by_cases slash : v.val = 47
    · have eq : v = 47 := Fin.ext slash
      subst v
      have src : Part c .SourceCharacter [single 47] [.terminal (input [single 47])] :=
        .ofRule (atoms := [.char .any]) (cond := .always) (by exact .head _) (Build.any _ _)
      have non : Part c .NonEscapeCharacter [single 47]
          [prod c .SourceCharacter [single 47] [.terminal (input [single 47])]] :=
        .ofRule (atoms := [.call .SourceCharacter []])
          (cond := .exclude ((SingleEscapeCharacter ++ DecimalDigit ++ [[120],[117]]) ++
            [[10],[13],[8232],[8233]])) (by exact .head _) src.only (by rfl)
      exact ⟨_,.ofRule (atoms := [.call .NonEscapeCharacter []]) (cond := .always)
        (by exact .tail _ (.head _)) non.only⟩
    have one : Part c .SingleEscapeCharacter [single v] [.terminal (input [single v])] := by
      refine .ofRule (atoms := [.chars [(single v).val]]) (cond := .always) ?_
        (.chars _ .nil)
      change Rule.mk [] [.chars [v.val]] .always ∈ rulesSingleEscapeCharacter
      simp [rulesSingleEscapeCharacter,Short] at ok ⊢
      omega
    exact ⟨_,.ofRule (atoms := [.call .SingleEscapeCharacter []]) (cond := .always)
      (by exact .head _) one.only⟩
  obtain ⟨ns,part⟩ := sub
  apply escaped part (.head _)
  change (do return UTF16.encode (← asPoint (characterEscape v.val))) = some [u]
  have point : asPoint u.val = some (single u) := by simp [asPoint,single,show u.val < 1114112 by omega]
  rw [val,point]
  exact congrArg some (encode_single u)

theorem hex_part (c : Config) (h : Hex x.val) :
    Part c .HexDigit [single x] [.terminal (input [single x])] := by
  refine .ofRule (atoms := [.chars [(single x).val]]) (cond := .always) ?_ (.chars _ .nil)
  change Rule.mk [] [.chars [x.val]] .always ∈ rulesHexDigit
  simp [rulesHexDigit,Hex] at h ⊢
  omega

theorem quad_escape (c : Config) (digits : Quad a b d e u) :
    character c [92,117,single a,single b,single d,single e] [u] := by
  have hexes := (hex_part c digits.1).cons ((hex_part c digits.2.1).cons
    ((hex_part c digits.2.2.1).cons (hex_part c digits.2.2.2.1).only))
  have hex := Part.ofRule (nt := .Hex4Digits) (cond := .always) (by exact .head _) hexes
  have uni := Part.ofRule (nt := .UnicodeEscapeSequence) (cond := .always) (by exact .head _)
    (Build.chars 117 hex.only)
  apply escaped uni (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  change (do return UTF16.encode (← unicodeEscape [117,a.val,b.val,d.val,e.val])) = some [u]
  have notOpen : a.val ≠ 123 := by have := digits.1; unfold Hex at this; omega
  have read := (read_quad _ _ _ _ _).mpr digits
  have point : asPoint u.val = some (single u) := by simp [asPoint,single,show u.val < 1114112 by omega]
  simp [unicodeEscape,notOpen,read,point,encode_single]

def Chars (c : Config) (ps : Source) (us : Units) :=
  (ps = [] ∧ us = []) ∨ ∃ ns, Part c .DoubleStringCharacters ps ns ∧ values ns = some us

theorem Chars.opt (chars : Chars c ps us) :
    ∃ ns, Build c [.opt (.call .DoubleStringCharacters [])] ps ns ∧ values ns = some us := by
  rcases chars with ⟨rfl,rfl⟩ | ⟨ns,part,eq⟩
  · exact ⟨[],.skip .nil,rfl⟩
  refine ⟨_,.take part.only,?_⟩
  have seen : (prod c .DoubleStringCharacters ps ns).fold evaluate = some us := eq
  simpa using values_cons _ seen (show values [] = some [] by rfl)

theorem Chars.cons (head : character c ps us) (tail : Chars c qs vs) :
    Chars c (ps ++ qs) (us ++ vs) := by
  obtain ⟨ns,part,val⟩ := head
  obtain ⟨more,rest,eq⟩ := tail.opt
  exact .inr ⟨_,.ofRule (cond := .always) (by exact .head _) (part.cons rest),values_cons _ val eq⟩

def Tail (c : Config) (ps : Source) (ys : Units) :=
  ∃ qs, ps = qs ++ [34] ∧ Chars c qs ys

theorem Tail.cons (head : character c ps us) (rest : Tail c qs ys) :
    Tail c (ps ++ qs) (us ++ ys) := by
  obtain ⟨ts,h,chars⟩ := rest
  exact ⟨_,by rw [h,List.append_assoc],Chars.cons head chars⟩

theorem ascii_head (u : Unit16) (small : u.val < 128)
    (spell : ps.flatMap encode = u :: xs) :
    ∃ rest, ps = single u :: rest ∧ rest.flatMap encode = xs := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    rw [List.flatMap_cons,encode] at spell
    split at spell
    · simp only [List.cons_append,List.nil_append,List.cons.injEq] at spell
      have eq : p.val = u.val := congrArg Fin.val spell.1
      exact ⟨_,congrArg (· :: ps) (Fin.ext eq),spell.2⟩
    · have eq := congrArg Fin.val (List.cons.inj spell).1
      simp only at eq
      omega

theorem trail_peel (body : Body (v :: xs) ys) (h : trail v) :
    ∃ zs, ys = v :: zs ∧ Body xs zs := by
  cases body with
  | plain _ rest => exact ⟨_,rfl,rest⟩
  | close | escape | unicode => contradiction

/-- The argument may be any preimage under UTF-16 encoding. Besides
the canonical scan, this covers a token whose source has two separate
surrogate code points in place of one supplementary scalar. -/
theorem preimage (c : Config) {xs ys : Units} {ps : Source}
    (body : Body xs ys) (spell : ps.flatMap encode = xs) : Tail c ps ys := by
  cases body with
  | close =>
    obtain ⟨rest,rfl,empty⟩ := ascii_head 34 (by decide) spell
    cases rest with
    | nil => exact ⟨[],rfl,.inl ⟨rfl,rfl⟩⟩
    | cons p ps =>
      rw [List.flatMap_cons,encode] at empty
      split at empty <;> contradiction
  | @plain xs ys u allowed rest =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [List.flatMap_cons] at spell
      have enc := encode.eq_def p
      split at enc <;> rw [enc] at spell
      · simp only [List.cons_append,List.nil_append,List.cons.injEq] at spell
        have eq : p.val = u.val := congrArg Fin.val spell.1
        have head := raw c p (by rwa [eq])
        rw [enc,spell.1] at head
        exact Tail.cons head (preimage c rest spell.2)
      · rename_i big
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at spell
        have tr : trail (⟨56320 + (p.val - 65536) % 1024, by omega⟩ : Unit16) := by
          unfold trail; simp only; omega
        rw [← spell.2] at rest
        obtain ⟨zs,rfl,sub⟩ := trail_peel rest tr
        have head := raw c p (by omega)
        rw [enc,spell.1] at head
        exact Tail.cons head (preimage c sub rfl)
  | @escape v xs ys u allowed val rest =>
    have small : v.val < 128 := by simp [Short] at allowed; omega
    obtain ⟨_,rfl,esc⟩ := ascii_head 92 (by decide) spell
    obtain ⟨_,rfl,more⟩ := ascii_head v small esc
    exact Tail.cons (short_escape c allowed val) (preimage c rest more)
  | @unicode a b d e u xs ys digits rest =>
    have small (x : Unit16) (h : Hex x.val) : x.val < 128 := by unfold Hex at h; omega
    obtain ⟨_,rfl,esc⟩ := ascii_head 92 (by decide) spell
    obtain ⟨_,rfl,first⟩ := ascii_head 117 (by decide) esc
    obtain ⟨_,rfl,second⟩ := ascii_head a (small _ digits.1) first
    obtain ⟨_,rfl,third⟩ := ascii_head b (small _ digits.2.1) second
    obtain ⟨_,rfl,fourth⟩ := ascii_head d (small _ digits.2.2.1) third
    obtain ⟨_,rfl,more⟩ := ascii_head e (small _ digits.2.2.2.1) fourth
    exact Tail.cons (quad_escape c digits) (preimage c rest more)
termination_by ps.length
decreasing_by all_goals subst_vars; simp <;> omega

theorem wrap_chars {ps : Source} (chars : Chars c ps ys) :
    ∃ ns, Part c .StringLiteral (34 :: ps ++ [34]) ns ∧ values ns = some ys := by
  have quote : (Node.terminal (input [34])).fold evaluate = some [] := rfl
  have pair : Build c [.chars [34]] [34] [.terminal (input [34])] := .chars 34 .nil
  rcases chars with ⟨rfl,rfl⟩ | ⟨ns,part,eq⟩
  · exact ⟨_,.ofRule (cond := .always) (by exact .head _) (.chars 34 (.skip pair)),rfl⟩
  refine ⟨_,.ofRule (cond := .always) (by exact .head _) (.chars 34 (.take (part.cons pair))),?_⟩
  have seen : (prod c .DoubleStringCharacters ps ns).fold evaluate = some ys := eq
  simpa using values_cons _ quote (values_cons _ seen
    (show values [.terminal (input [34])] = some [] by rfl))

theorem wrap_preimage (body : Body xs ys) (c : Config) (spell : ps.flatMap encode = 34 :: xs) :
    ∃ ns, Part c .StringLiteral ps ns ∧ values ns = some ys := by
  obtain ⟨rest,rfl,more⟩ := ascii_head 34 (by decide) spell
  obtain ⟨_,rfl,chars⟩ := preimage c body more
  exact wrap_chars chars

theorem encoded_points (xs : Units) : (points xs).flatMap encode = xs := by
  simp only [points,List.flatMap_map]
  exact scan_roundtrip xs

theorem wrap (body : Body xs ys) (c : Config) :
    ∃ ns, Part c .StringLiteral (points (34::xs)) ns ∧ values ns = some ys :=
  wrap_preimage body c (encoded_points _)

theorem singleton (d : Parse c nt [] ts) : d.forest = [root d] := by
  cases d with
  | call _ _ _ _ tail => cases tail; simp [root,Derivation.forest]

theorem parse_preimage {xs ys : Units} (body : Body xs ys) (c : Config)
    (spell : ps.flatMap encode = 34 :: xs) :
    ∃ d : Parse c .StringLiteral [] (input ps),
      (root d).fold evaluate = some ys ∧ ∀ strict, validString strict (root d) = true := by
  obtain ⟨ns,part,val⟩ := wrap_preimage body c spell
  have p := part.only.parses (fun _ => false) []
  rw [List.append_nil] at p
  obtain ⟨d,forest⟩ := p
  rw [singleton,List.cons.injEq] at forest
  refine ⟨d,?_⟩
  rw [forest.1]
  refine ⟨val,?_⟩
  intro strict
  have legacy := part.only.good .LegacyOctalEscapeSequence (.inl rfl)
  have decimal := part.only.good .NonOctalDecimalEscapeSequence (.inr rfl)
  change ((prod c .StringLiteral ps ns).contains .LegacyOctalEscapeSequence || false) = false at legacy
  change ((prod c .StringLiteral ps ns).contains .NonOctalDecimalEscapeSequence || false) = false at decimal
  simp [validString] at legacy decimal ⊢
  simp [legacy,decimal]

theorem parse {xs ys : Units} (body : Body xs ys) (c : Config) :
    ∃ d : Parse c .StringLiteral [] (input (points (34::xs))),
      (root d).fold evaluate = some ys ∧ ∀ strict, validString strict (root d) = true :=
  parse_preimage body c (encoded_points _)

theorem lex (c : Config) (body : Body xs ys) (rest : Source) :
    lexical c .StringLiteral (points (34::xs) ++ rest) rest := by
  obtain ⟨ns,part,val⟩ := wrap body c
  obtain ⟨d,_⟩ := part.only.parses (fun _ => false) (input rest)
  unfold lexical
  rw [show ∀ a b, input (a ++ b) = input a ++ input b by intros; exact List.map_append]
  exact ⟨d⟩

end Quoted
open Quoted

theorem string_literal_for (c : Config) {tail : Units} {s : JSString}
    (body : JSONText.Body tail s.val) :
    let chunk := (UTF16.scan (34::tail)).map UTF16.Read.point
    ∃ d : Parse c .StringLiteral [] (input chunk),
      stringSV (root d) = some s ∧ ∀ strict, validString strict (root d) = true := by
  obtain ⟨d,val,valid⟩ := Quoted.parse body c
  refine ⟨d,?_,valid⟩
  change ((root d).fold evaluate >>= fromUnits) = some s
  rw [val]
  simp [fromUnits,s.property]

theorem string_literal {tail : Units} {s : JSString} (body : JSONText.Body tail s.val) :
    let chunk := (UTF16.scan (34::tail)).map UTF16.Read.point
    ∃ d : Parse {} .StringLiteral [] (input chunk),
      stringSV (root d) = some s ∧ ∀ strict, validString strict (root d) = true :=
  string_literal_for {} body


namespace Quoted
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

/- Maximality. The closing quote is determined by the source, even
if a competing derivation uses productions outside the JSON subset.
Only the single point immediately after a backslash can be a quote
or backslash inside an escape. The finite closure below is checked
against every generated rule for the numeric and continuation forms. -/
def plainSymbols : List NT :=
  [.LineTerminatorSequence,.LegacyOctalEscapeSequence,.NonZeroOctalDigit,.OctalDigit,
   .ZeroToThree,.FourToSeven,.NonOctalDecimalEscapeSequence,.HexEscapeSequence,
   .UnicodeEscapeSequence,.Hex4Digits,.HexDigit,.CodePoint,.HexDigits,.NumericLiteralSeparator]

def ordinary (n : Nat) : Bool := n != 34 && n != 92

def fixed : Atom → Bool
  | .chars ds => !ds.isEmpty && ds.all ordinary
  | .call nt _ => plainSymbols.contains nt
  | .look .. => true
  | _ => false

def consumes : Atom → Bool
  | .look .. => false
  | _ => true

theorem fixed_rules (c : Config) (nt : NT) (known : plainSymbols.contains nt) :
    (productions c nt).all (fun r => r.rhs.all fixed && r.rhs.any consumes) = true := by
  simp [plainSymbols] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem spell_append (a b : Stream) : spelling (a ++ b) = spelling a ++ spelling b := Grammar.spelling_append a b

theorem fixed_sound (d : Derivation c (productions c) ρ atoms start rest)
    (ok : atoms.all fixed = true) :
    ∃ ds, spelling start = ds ++ spelling rest ∧ ds.all ordinary = true ∧
      (atoms.any consumes = true → ds ≠ []) := by
  induction d with
  | done => exact ⟨[],rfl,rfl,by intro h; contradiction⟩
  | word | char | noLT | skip | take | token => simp [fixed] at ok
  | look _ _ ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact ih ok.2
  | chars eq _ ih =>
    simp only [List.all_cons,Bool.and_eq_true,fixed] at ok
    obtain ⟨xs,src,plain,_⟩ := ih ok.2
    refine ⟨_ ++ xs,?_,List.all_append.trans (by rw [ok.1.2,plain]; rfl),?_⟩
    · rw [spell_append,StringNumeric.spell_input,eq,src,List.append_assoc]
    · simp at ok
      simp [ok.1.1]
  | call rule _ _ _ _ sub next =>
    simp only [List.all_cons,Bool.and_eq_true,fixed] at ok
    have checked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (fixed_rules c _ ok.1) _ rule)
    obtain ⟨pre,first,clear,nonempty⟩ := sub checked.1
    obtain ⟨post,last,clear',_⟩ := next ok.2
    exact ⟨pre ++ post,by rw [first,last,List.append_assoc],by simp [clear,clear'],
      fun _ => by simp [nonempty checked.2]⟩

def Reads (c : Config) (atoms : List Atom) (ds : List Nat) : Prop :=
  ∃ ρ start rest, Nonempty (Derivation c (productions c) ρ atoms start rest) ∧
    spelling start = ds ++ spelling rest

def Matches (c : Config) (nt : NT) (ds : List Nat) : Prop :=
  ∃ r ∈ productions c nt, r.check.holds c ds = true ∧ Reads c r.rhs ds

variable {c : Config} {nt : NT} {atoms : List Atom} {ds xs : List Nat}

theorem Reads.done (h : Reads c [] ds) : ds = [] := by
  obtain ⟨_,_,_,⟨d⟩,eq⟩ := h
  cases d
  exact (List.append_cancel_right (show [] ++ _ = ds ++ _ from eq)).symm

theorem Reads.chars (h : Reads c (.chars xs :: atoms) ds) :
    ∃ tail, ds = xs ++ tail ∧ Reads c atoms tail := by
  obtain ⟨ρ,_,_,⟨d⟩,eq⟩ := h
  cases d with
  | chars spell rest =>
    obtain ⟨part,cut⟩ := rest.suffix
    have tail := (congrArg spelling cut).trans (spell_append _ _)
    rw [spell_append,StringNumeric.spell_input,spell,tail,← List.append_assoc] at eq
    exact ⟨_,(List.append_cancel_right eq).symm,_,_,_,⟨rest⟩,tail⟩

theorem Reads.chars_only (h : Reads c [.chars xs] ds) : ds = xs := by
  obtain ⟨_,eq,rest⟩ := h.chars
  rw [eq,rest.done,List.append_nil]

theorem Reads.call (h : Reads c (.call nt [] :: atoms) ds) :
    ∃ first tail, ds = first ++ tail ∧ Matches c nt first ∧ Reads c atoms tail := by
  obtain ⟨ρ,_,_,⟨d⟩,eq⟩ := h
  cases d with
  | call rule _ sub check rest =>
    obtain ⟨part,cut⟩ := rest.suffix
    have tail := (congrArg spelling cut).trans (spell_append _ _)
    rw [spell_append,tail,← List.append_assoc] at eq
    exact ⟨_,_,(List.append_cancel_right eq).symm,
      ⟨_,rule,check,_,_,_,⟨sub⟩,spell_append _ _⟩,_,_,_,⟨rest⟩,tail⟩

theorem Reads.only (h : Reads c [.call nt []] ds) : Matches c nt ds := by
  obtain ⟨_,_,eq,part,rest⟩ := h.call
  rwa [eq,rest.done,List.append_nil]

theorem Reads.opt (h : Reads c (.opt atom :: atoms) ds) :
    Reads c atoms ds ∨ Reads c (atom :: atoms) ds := by
  obtain ⟨_,_,_,⟨d⟩,eq⟩ := h
  cases d with
  | skip tail => exact .inl ⟨_,_,_,⟨tail⟩,eq⟩
  | take tail => exact .inr ⟨_,_,_,⟨tail⟩,eq⟩

theorem Matches.plain (h : Matches c nt ds) (known : plainSymbols.contains nt) :
    ds.all ordinary = true ∧ ds ≠ [] := by
  obtain ⟨_,member,_,_,_,_,⟨d⟩,src⟩ := h
  have checked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (fixed_rules c nt known) _ member)
  obtain ⟨_,eq,ok,pos⟩ := fixed_sound d checked.1
  have same := List.append_cancel_right (src.symm.trans eq)
  rw [same]
  exact ⟨ok,pos checked.2⟩

theorem source_point (h : Matches c .SourceCharacter ds) : ∃ n, ds = [n] := by
  obtain ⟨r,member,_,sub⟩ := h
  change r ∈ rulesSourceCharacter at member
  simp [rulesSourceCharacter] at member
  subst r
  obtain ⟨_,_,_,⟨d⟩,eq⟩ := sub
  cases d with
  | @char _ _ _ _ _ p _ rest =>
    cases rest
    exact ⟨p.val,(List.append_cancel_right (show [p.val] ++ _ = ds ++ _ from eq)).symm⟩
theorem Reads.look (h : Reads c (.look b groups :: atoms) ds) : Reads c atoms ds := by
  obtain ⟨_,_,_,⟨d⟩,eq⟩ := h
  cases d with
  | look _ tail => exact ⟨_,_,_,⟨tail⟩,eq⟩

theorem char_escape (h : Matches c .CharacterEscapeSequence ds) : ∃ n, ds = [n] := by
  obtain ⟨r,member,_,sub⟩ := h
  change r ∈ rulesCharacterEscapeSequence at member
  simp [rulesCharacterEscapeSequence] at member
  rcases member with rfl | rfl
  · obtain ⟨r,member,_,sub⟩ := sub.only
    change r ∈ rulesSingleEscapeCharacter at member
    simp [rulesSingleEscapeCharacter] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_,sub.chars_only⟩
  · obtain ⟨r,member,_,sub⟩ := sub.only
    change r ∈ rulesNonEscapeCharacter at member
    simp [rulesNonEscapeCharacter] at member
    subst r
    exact source_point sub.only

def Escaped (ds : List Nat) : Prop := ∃ n tail, ds = n :: tail ∧ tail.all ordinary = true

theorem escaped_plain (plain : ds.all ordinary = true ∧ ds ≠ []) : Escaped ds := by
  cases ds with
  | nil => exact False.elim (plain.2 rfl)
  | cons n ds => exact ⟨n,ds,rfl,(Bool.and_eq_true_iff.mp plain.1).2⟩

theorem escape_form (h : Matches c .EscapeSequence ds) : Escaped ds := by
  obtain ⟨r,member,_,sub⟩ := h
  change r ∈ rulesEscapeSequence at member
  simp [rulesEscapeSequence] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨n,rfl⟩ := char_escape sub.only
    exact ⟨n,[],rfl,rfl⟩
  · obtain ⟨tail,rfl,rest⟩ := sub.chars
    rw [rest.look.done]
    exact ⟨48,[],rfl,rfl⟩
  all_goals exact escaped_plain (sub.only.plain (by decide))

def closing : Bool → List Nat → Option (List Nat)
  | _, [] => none
  | true, _ :: rest => closing false rest
  | false, n :: rest => if n = 34 then some rest else closing (n == 92) rest

def Transparent (ds : List Nat) := ∀ suffix,
  closing false (ds ++ suffix) = closing false suffix

theorem transparent_plain (clear : ds.all ordinary = true) : Transparent ds := by
  induction ds with
  | nil => intro; rfl
  | cons x xs ih =>
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp clear
    simp [ordinary] at a
    intro suffix
    simpa [closing,a,beq_eq_false_iff_ne.mpr a.2] using ih b suffix

theorem transparent_escape (ok : Escaped ds) : Transparent (92 :: ds) := by
  obtain ⟨n,tail,rfl,plain⟩ := ok
  exact fun suffix => transparent_plain (ds := tail) plain suffix

theorem double_char (h : Matches c .DoubleStringCharacter ds) : ds ≠ [] ∧ Transparent ds := by
  obtain ⟨r,member,check,sub⟩ := h
  change r ∈ rulesDoubleStringCharacter at member
  simp [rulesDoubleStringCharacter] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨n,rfl⟩ := source_point sub.only
    simp [Condition.holds] at check
    exact ⟨by simp,transparent_plain (by simp [ordinary,check])⟩
  · rw [sub.chars_only]; exact ⟨by simp,transparent_plain (by decide)⟩
  · rw [sub.chars_only]; exact ⟨by simp,transparent_plain (by decide)⟩
  · obtain ⟨tail,rfl,rest⟩ := sub.chars
    exact ⟨by simp,transparent_escape (escape_form rest.only)⟩
  · obtain ⟨r,member,_,sub⟩ := sub.only
    change r ∈ rulesLineContinuation at member
    simp [rulesLineContinuation] at member
    subst r
    obtain ⟨tail,rfl,rest⟩ := sub.chars
    exact ⟨by simp,transparent_escape (escaped_plain (rest.only.plain (by decide)))⟩

theorem double_chars {ds : List Nat} (h : Matches c .DoubleStringCharacters ds) :
    Transparent ds := by
  obtain ⟨r,member,_,sub⟩ := h
  change r ∈ rulesDoubleStringCharacters at member
  simp [rulesDoubleStringCharacters] at member
  subst r
  obtain ⟨first,tail,eq,one,rest⟩ := sub.call
  have ⟨nonempty,skip⟩ := double_char one
  intro suffix
  rw [eq,List.append_assoc,skip]
  rcases rest.opt with empty | more
  · rw [empty.done]; rfl
  · exact double_chars more.only suffix
termination_by ds.length
decreasing_by
  rw [eq,List.length_append]
  have := List.length_pos_iff.mpr nonempty
  omega

theorem literal_end (h : Matches c .StringLiteral ds) (suffix : List Nat)
    (first : (ds ++ suffix).head? = some 34) :
    closing false (ds ++ suffix).tail = some suffix := by
  obtain ⟨r,member,_,sub⟩ := h
  change r ∈ rulesStringLiteral at member
  simp [rulesStringLiteral] at member
  rcases member with rfl | rfl
  · obtain ⟨tail,rfl,rest⟩ := sub.chars
    rcases rest.opt with empty | more
    · rw [empty.chars_only]; rfl
    · obtain ⟨chars,last,rfl,sequence,quote⟩ := more.call
      rw [quote.chars_only]
      change closing false ((chars ++ [34]) ++ suffix) = some suffix
      rw [List.append_assoc,double_chars sequence]
      rfl
  · obtain ⟨tail,rfl,rest⟩ := sub.chars
    simp at first

theorem lexical_end (h : lexical c .StringLiteral src rest)
    (first : (src.map Fin.val).head? = some 34) :
    closing false (src.map Fin.val).tail = some (rest.map Fin.val) := by
  obtain ⟨d⟩ := h
  obtain ⟨part,eq⟩ := d.suffix
  have spelled := (congrArg spelling eq).trans (spell_append _ _)
  have observed : Reads c [.call .StringLiteral []] (spelling part) := ⟨_,_,_,⟨d⟩,spelled⟩
  rw [StringNumeric.spell_input,StringNumeric.spell_input] at spelled
  rw [spelled] at first ⊢
  exact literal_end observed.only _ first

end Quoted

theorem string_token_for (c : Config) (body : JSONText.Body tail decoded) (rest : Source) :
    let chunk := (UTF16.scan (34 :: tail)).map UTF16.Read.point
    Nonempty (Parse c .StringLiteral [] (input chunk)) ∧
      lexical c .StringLiteral (chunk ++ rest) rest ∧
      ∀ other, lexical c .StringLiteral (chunk ++ rest) other → rest.length ≤ other.length := by
  obtain ⟨d,_⟩ := Quoted.parse body c
  have yes := Quoted.lex c body rest
  refine ⟨⟨d⟩,yes,?_⟩
  intro other alt
  have first : ((points (34 :: tail) ++ rest).map Fin.val).head? = some 34 := by
    rw [points_ascii 34 _ (by decide)]
    rfl
  have eq := (lexical_end yes first).symm.trans (lexical_end alt first)
  simpa using Nat.le_of_eq (congrArg List.length (Option.some.inj eq))

theorem string_token (body : JSONText.Body tail decoded) (rest : Source) :
    let chunk := (UTF16.scan (34 :: tail)).map UTF16.Read.point
    Nonempty (Parse {} .StringLiteral [] (input chunk)) ∧
      lexical {} .StringLiteral (chunk ++ rest) rest ∧
      ∀ other, lexical {} .StringLiteral (chunk ++ rest) other → rest.length ≤ other.length :=
  string_token_for {} body rest


/-- A value-preserving token witness works independently of leading
trivia, numeric rounding choice and the ambient strictness mode. -/
theorem string_witness (c : Config) (t : Token) (source s : JSString)
    (form : JSONText.Quoted source s) (spell : t.text.flatMap UTF16.encode = source.val) :
    ∃ p : Parse c .StringLiteral [] (input t.text),
      stringSV (.token .StringLiteral t [root p]) = some s ∧
      ∀ choice strict, literalValue choice strict (.token .StringLiteral t [root p]) = some (.string s) := by
  obtain ⟨tail,eq,body⟩ := form
  obtain ⟨p,val,ok⟩ := parse_preimage body c (spell.trans eq)
  refine ⟨p,?_,?_⟩
  · have token := values_cons _ val (show values [] = some [] by rfl)
    change (values [root p] >>= fromUnits) = some s
    rw [token]
    simp [fromUnits,s.property]
  · have sv : stringSV (root p) = some s := by
      change ((root p).fold evaluate >>= fromUnits) = some s
      rw [val]
      simp [fromUnits,s.property]
    intro choice strict
    simp [literalValue,ok,sv,guard]

theorem string_value (c : Config) (choice : NumericText.Choice) (t : Token) (source s : JSString)
    (form : JSONText.Quoted source s) (spell : t.text.flatMap UTF16.encode = source.val) :
    ∃ p : Parse c .StringLiteral [] (input t.text),
      literalValue choice false (.token .StringLiteral t [root p]) = some (.string s) := by
  obtain ⟨p,_,value⟩ := string_witness c t source s form spell
  exact ⟨p,value choice false⟩

end Ecma262.Grammar.JSONScript
