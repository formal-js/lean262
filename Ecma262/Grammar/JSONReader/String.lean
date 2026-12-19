module

public import Ecma262.Grammar.JSONScript.String

@[expose] public section

namespace Ecma262.Grammar.JSONReader.Quotation
open JSONText UTF16 JSONScript.Quoted

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/- Each step constructs a genuine lexical derivation and checks the
StringValue of its forest. The lexical tree remains available at run time. -/
structure Build (c : Config) (atoms : List Atom) (ps : Source) (nodes : List Node) where
  parses : ∀ (ρ : Env) (rest : Stream),
    { d : Derivation c (productions c) ρ atoms (input ps ++ rest) rest // d.forest = nodes }
  good : clean nodes

variable {c : Config} {ps qs : Source} {nodes ns : List Node} {atoms more : List Atom}
    {nt : NT} {cond : Condition}

def Build.nil : Build c [] [] [] := ⟨fun _ _ => ⟨.done,rfl⟩,clean_nil⟩

def Build.chars (p : CodePoint) (next : Build c atoms ps nodes) :
    Build c (.chars [p.val] :: atoms) (p::ps) (.terminal (input [p]) :: nodes) := by
  refine ⟨?_,clean_term _ next.good⟩
  intro ρ rest
  obtain ⟨d,rfl⟩ := next.parses ρ rest
  exact ⟨.chars (ps := [p]) rfl d,rfl⟩

def Build.any (c : Config) (p : CodePoint) :
    Build c [.char .any] [p] [.terminal (input [p])] :=
  ⟨fun _ _ => ⟨.char (p := p) rfl .done,rfl⟩,clean_term _ clean_nil⟩

def Build.skip (next : Build c atoms ps nodes) :
    Build c (.opt a :: atoms) ps nodes := by
  refine ⟨?_,next.good⟩
  intro ρ rest
  obtain ⟨d,rfl⟩ := next.parses ρ rest
  exact ⟨.skip d,rfl⟩

def Build.take (next : Build c (a :: atoms) ps nodes) :
    Build c (.opt a :: atoms) ps nodes := by
  refine ⟨?_,next.good⟩
  intro ρ rest
  obtain ⟨d,rfl⟩ := next.parses ρ rest
  exact ⟨.take d,rfl⟩

structure Part (c : Config) (nt : NT) (ps : Source) (ns : List Node) where
  atoms : List Atom
  cond : Condition
  member : Rule.mk [] atoms cond ∈ productions c nt
  check : cond.holds c (spelling (input ps)) = true
  body : Build c atoms ps ns
  noLegacy : nt ≠ .LegacyOctalEscapeSequence
  noDecimal : nt ≠ .NonOctalDecimalEscapeSequence

def Part.ofRule (member : Rule.mk [] atoms cond ∈ productions c nt)
    (body : Build c atoms ps ns)
    (check : cond.holds c (spelling (input ps)) = true := by rfl)
    (a : nt ≠ .LegacyOctalEscapeSequence := by decide)
    (b : nt ≠ .NonOctalDecimalEscapeSequence := by decide) :
    Part c nt ps ns := ⟨_,_,member,check,body,a,b⟩

def Part.cons (first : Part c nt ps ns) (next : Build c more qs nodes) :
    Build c (.call nt [] :: more) (ps ++ qs) (prod c nt ps ns :: nodes) := by
  obtain ⟨atoms,cond,member,ok,body,a,b⟩ := first
  refine ⟨?_,clean_prod _ _ _ a b body.good next.good⟩
  intro ρ rest
  obtain ⟨d,rfl⟩ := next.parses ρ rest
  obtain ⟨sub,rfl⟩ := body.parses (bindArgs c ρ []) (input qs ++ rest)
  rw [show input (ps ++ qs) = input ps ++ input qs from List.map_append,List.append_assoc]
  exact ⟨.call (part := input ps) member (by simp) sub ok d,rfl⟩

def Part.only (first : Part c nt ps ns) :
    Build c [.call nt []] ps [prod c nt ps ns] := by
  have one := first.cons Build.nil
  rw [List.append_nil] at one
  exact one

structure character (c : Config) (ps : Source) (v : Units) where
  ns : List Node
  part : Part c .DoubleStringCharacter ps ns
  value : (prod c .DoubleStringCharacter ps ns).fold evaluate = some v

def raw (c : Config) (p : CodePoint) (ok : 32 ≤ p.val ∧ p.val ≠ 34 ∧ p.val ≠ 92) :
    character c [p] (encode p) := by
  have value : asPoint p.val = some p := by simp [asPoint,p.isLt]
  have src : Part c .SourceCharacter [p] [.terminal (input [p])] :=
    .ofRule (atoms := [.char .any]) (cond := .always) (by exact .head _) (Build.any c p)
  if ls : p.val = 8232 then
    refine ⟨[.terminal (input [p])],Part.ofRule (atoms := [.chars [8232]]) (cond := .always)
        (by exact .tail _ (.head _)) ?_,?_⟩
    · exact (show Build c [.chars [8232]] [p] [.terminal (input [p])] from
        by rw [← ls]; exact .chars p .nil)
    · change (do return UTF16.encode (← asPoint p.val)) = some (encode p)
      rw [value]; rfl
  else if ps : p.val = 8233 then
    refine ⟨[.terminal (input [p])],Part.ofRule (atoms := [.chars [8233]]) (cond := .always)
        (by exact .tail _ (.tail _ (.head _))) ?_,?_⟩
    · exact (show Build c [.chars [8233]] [p] [.terminal (input [p])] from
        by rw [← ps]; exact .chars p .nil)
    · change (do return UTF16.encode (← asPoint p.val)) = some (encode p)
      rw [value]; rfl
  else
    refine ⟨_,Part.ofRule (atoms := [.call .SourceCharacter []])
    (cond := .exclude ([[34]] ++ [[92]] ++ [[10],[13],[8232],[8233]]))
    (by exact .head _) src.only ?_,?_⟩
    · simp [Condition.holds,StringNumeric.spell_input,ls,ps,ok]
      omega
    · change (do return UTF16.encode (← asPoint p.val)) = some (encode p)
      rw [value]; rfl

def escaped (first : Part c nt ps ns)
    (member : Rule.mk [] [.call nt []] .always ∈ rulesEscapeSequence)
    (val : escapeSV (prod c .EscapeSequence ps [prod c nt ps ns]) = some us) :
    character c (92 :: ps) us := by
  have esc : Part c .EscapeSequence ps [prod c nt ps ns] :=
    .ofRule member first.only
  refine ⟨_,Part.ofRule (atoms := [.chars [92],.call .EscapeSequence []]) (cond := .always)
    (by exact .tail _ (.tail _ (.tail _ (.head _)))) (.chars 92 esc.only),val⟩

def short_escape (c : Config) (ok : Short v) (val : characterEscape v.val = u.val) :
    character c [92,single v] [u] := by
  have sub : Σ ns, Part c .CharacterEscapeSequence [single v] ns := by
    if slash : v.val = 47 then
      have eq : v = 47 := Fin.ext slash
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
    else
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

def hex_part (c : Config) (h : Hex x.val) :
    Part c .HexDigit [single x] [.terminal (input [single x])] := by
  refine .ofRule (atoms := [.chars [(single x).val]]) (cond := .always) ?_ (.chars _ .nil)
  change Rule.mk [] [.chars [x.val]] .always ∈ rulesHexDigit
  simp [rulesHexDigit,Hex] at h ⊢
  omega

def quad_escape (c : Config) (digits : Quad a b d e u) :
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


inductive Chars (c : Config) : Source → Units → Type where
  | empty : Chars c [] []
  | full {ps : Source} (ns : List Node) (part : Part c .DoubleStringCharacters ps ns)
      (value : values ns = some us) : Chars c ps us

structure Opt (c : Config) (ps : Source) (us : Units) where
  ns : List Node
  body : Build c [.opt (.call .DoubleStringCharacters [])] ps ns
  value : values ns = some us

def Chars.opt (chars : Chars c ps us) : Opt c ps us := by
  cases chars with
  | empty => exact ⟨[],.skip .nil,rfl⟩
  | full ns part eq =>
    refine ⟨_,.take part.only,?_⟩
    have seen : (prod c .DoubleStringCharacters ps ns).fold evaluate = some us := eq
    simpa using values_cons _ seen (show values [] = some [] by rfl)

def Chars.cons (head : character c ps us) (tail : Chars c qs vs) :
    Chars c (ps ++ qs) (us ++ vs) := by
  obtain ⟨ns,part,val⟩ := head
  obtain ⟨more,rest,eq⟩ := tail.opt
  exact .full _ (.ofRule (cond := .always) (by exact .head _) (part.cons rest)) (values_cons _ val eq)

structure Tail (c : Config) (ps : Source) (ys : Units) where
  body : Source
  span : ps = body ++ [34]
  chars : Chars c body ys

def Tail.cons (head : character c ps us) (rest : Tail c qs ys) :
    Tail c (ps ++ qs) (us ++ ys) := by
  obtain ⟨ts,h,chars⟩ := rest
  exact ⟨_,by rw [h,List.append_assoc],Chars.cons head chars⟩

theorem short_body (h : Body (92 :: v :: xs) (u :: ys)) (short : v ≠ 117) :
    Short v ∧ characterEscape v.val = u.val ∧ Body xs ys := by
  cases h with
  | plain no _ => exact (no.2.2 rfl).elim
  | escape ok val sub => exact ⟨ok,val,sub⟩
  | unicode => contradiction

theorem hex_body (h : Body (92 :: 117 :: xs) (u :: ys)) :
    ∃ a b d e rest, xs = a::b::d::e::rest ∧ Quad a b d e u ∧ Body rest ys := by
  cases h with
  | plain no _ => exact (no.2.2 rfl).elim
  | escape ok _ _ => exact (by unfold Short; decide : ¬ Short 117) ok |>.elim
  | unicode digits rest => exact ⟨_,_,_,_,_,rfl,digits,rest⟩

theorem ordinary_body (h : Body (u :: xs) (v :: ys)) (plain : u ≠ 92) :
    u = v ∧ (32 ≤ u.val ∧ u.val ≠ 34 ∧ u.val ≠ 92) ∧ Body xs ys := by
  cases h with
  | plain allowed rest => exact ⟨rfl,allowed,rest⟩
  | escape | unicode => contradiction

theorem pair_allowed {u w : Unit16} (pairable : lead u ∧ trail w) :
    32 ≤ (pair u w pairable).val ∧ (pair u w pairable).val ≠ 34 ∧ (pair u w pairable).val ≠ 92 := by
  unfold pair
  simp only
  omega

def decode (c : Config) (xs ys : Units) (h : Body xs ys) : Tail c (points xs) ys := by
  match outer : xs,ys with
  | [],_ => exact False.elim (by cases h)
  | u::xs, [] =>
    have eq : u :: xs = [34] := by cases h; rfl
    rw [eq]
    exact ⟨[],rfl,.empty⟩
  | u::xs, v::ys =>
    if esc : u = 92 then
      subst u
      match inner : xs with
      | [] => exact False.elim (by cases h with | plain no _ => exact no.2.2 rfl)
      | mark :: more =>
        if unicode : mark = 117 then
          subst mark
          have data := hex_body h
          if size : 4 ≤ more.length then
            let a := more[0]'(by omega)
            let b := more[1]'(by omega)
            let d := more[2]'(by omega)
            let e := more[3]'(by omega)
            have info : more = a::b::d::e::more.drop 4 ∧ Quad a b d e v ∧ Body (more.drop 4) ys := by
              obtain ⟨_,_,_,_,_,rfl,digits,rest⟩ := data
              exact ⟨rfl,digits,rest⟩
            have small (x : Unit16) (ok : Hex x.val) : x.val < 128 := by unfold Hex at ok; omega
            have spell : points (92::117::more) =
                [92,117,single a,single b,single d,single e] ++ points (more.drop 4) := by
              conv => lhs; rw [info.1]
              rw [points_ascii _ _ (by decide),points_ascii _ _ (by decide),
                points_ascii _ _ (small a info.2.1.1),points_ascii _ _ (small b info.2.1.2.1),
                points_ascii _ _ (small d info.2.1.2.2.1),points_ascii _ _ (small e info.2.1.2.2.2.1)]
              rfl
            rw [spell]
            exact Tail.cons (quad_escape c info.2.1) (decode c _ _ info.2.2)
          else
            exact False.elim (by obtain ⟨_,_,_,_,_,rfl,_⟩ := data; simp at size)
        else
          have info := short_body h unicode
          have small : mark.val < 128 := by have h := info.1; simp [Short] at h; omega
          rw [points_ascii _ _ (by decide),points_ascii _ _ small]
          exact Tail.cons (short_escape c info.1 info.2.1) (decode c _ _ info.2.2)
    else
      have info := ordinary_body h esc
      have one := raw c (single u) info.2.1
      rw [encode_single,info.1] at one
      subst_vars
      match inner : xs with
      | [] => exact False.elim (by have bad := info.2.2; cases bad)
      | w :: rest =>
        if pairable : lead u ∧ trail w then
          have sub := trail_peel info.2.2 pairable.2
          have tail : ys = w :: ys.tail ∧ Body rest ys.tail := by
            obtain ⟨_,rfl,k⟩ := sub
            exact ⟨rfl,k⟩
          have both := raw c (pair u w pairable) (pair_allowed pairable)
          rw [encode_pair] at both
          rw [points_pair u w rest pairable,← info.1,tail.1]
          exact Tail.cons both (decode c _ _ tail.2)
        else
          rw [points_single _ _ (by rintro a b eq; cases eq; exact pairable),info.1]
          exact Tail.cons one (decode c _ _ info.2.2)
termination_by xs.length
decreasing_by all_goals subst_vars; simp <;> omega

structure Result (c : Config) (ps : Source) (ys : Units) where
  ns : List Node
  part : Part c .StringLiteral ps ns
  value : values ns = some ys

def wrap_chars {ps : Source} (chars : Chars c ps ys) :
    Result c (34 :: ps ++ [34]) ys := by
  have quote : (Node.terminal (input [34])).fold evaluate = some [] := rfl
  have pair : Build c [.chars [34]] [34] [.terminal (input [34])] := .chars 34 .nil
  cases chars with
  | empty => exact ⟨_,.ofRule (cond := .always) (.head _) (.chars 34 (.skip pair)),rfl⟩
  | full ns part eq =>
    refine ⟨_,.ofRule (cond := .always) (.head _) (.chars 34 (.take (part.cons pair))),?_⟩
    have seen : (prod c .DoubleStringCharacters ps ns).fold evaluate = some ys := eq
    simpa using values_cons _ quote (values_cons _ seen
    (show values [.terminal (input [34])] = some [] by rfl))


def wrap (xs ys : Units) (body : Body xs ys) (c : Config) :
    Result c (points (34::xs)) ys := by
  have made := decode c xs ys body
  rw [points_ascii _ _ (by decide),made.span]
  exact wrap_chars made.chars

def parse (xs ys : Units) (body : Body xs ys) (c : Config) :
    {d : Parse c .StringLiteral [] (input (points (34::xs))) //
      (root d).fold evaluate = some ys ∧ ∀ strict, validString strict (root d) = true} := by
  obtain ⟨ns,part,val⟩ := wrap xs ys body c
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
  change ((prod c .StringLiteral (points (34::xs)) ns).contains .LegacyOctalEscapeSequence || false) = false at legacy
  change ((prod c .StringLiteral (points (34::xs)) ns).contains .NonOctalDecimalEscapeSequence || false) = false at decimal
  simp [validString] at legacy decimal ⊢
  simp [legacy,decimal]


def string (c : Config) (t : Token) (source s : JSString)
    (form : JSONText.Quoted source s) (canonical : t.text = UTF16.stringToCodePoints source) :
    {p : Parse c .StringLiteral [] (input t.text) //
      stringSV (.token .StringLiteral t [root p]) = some s ∧
      ∀ choice strict, literalValue choice strict (.token .StringLiteral t [root p]) = some (.string s)} := by
  have body : Body source.val.tail s.val := by
    obtain ⟨_,spell,h⟩ := form
    rw [spell]
    exact h
  have same : t.text = points (34::source.val.tail) := by
    obtain ⟨_,spell,_⟩ := form
    rw [canonical]
    change points source.val = _
    rw [spell]
    rfl
  have parsed := parse _ _ body c
  rw [← same] at parsed
  obtain ⟨p,val,ok⟩ := parsed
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

end Ecma262.Grammar.JSONReader.Quotation
