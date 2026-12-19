module

public import Ecma262.Grammar.ParseFailure.First
public import Ecma262.Grammar.Tree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.PatternEarlyAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {c : Config} {ρ : Env} {args : List Argument} {atoms : List Atom}
  {ts rest tail : Stream} {lb dots id : Token}

private def notDot : List NT :=
  [.Elision,.BindingElementList,.BindingElisionElement,.BindingElement,.SingleNameBinding,
   .BindingIdentifier,.BindingPattern,.ObjectBindingPattern,.ArrayBindingPattern,.Identifier,
   .IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart]

private theorem excludes (c : Config) : ParseFailure.Closed c notDot 46 := by rfl

private theorem cut {nt : NT}
    (d : Derivation c (productions c) ρ (.call nt args :: atoms) ts rest) :
    ∃ r ∈ productions c nt, ∃ mid,
      Nonempty (Derivation c (productions c) (bindArgs c ρ args) r.rhs ts mid) ∧
      Nonempty (Derivation c (productions c) ρ atoms mid rest) := by
  cases d with | call use _ sub _ next => exact ⟨_,use,_,⟨sub⟩,⟨next⟩⟩

private theorem extent (d : Derivation c (productions c) ρ [.call .Identifier args] ts rest) :
    ∃ t, ts = t :: rest := by
  obtain ⟨r,mem,_,⟨sub⟩,⟨done⟩⟩ := cut d
  change r ∈ rulesIdentifier at mem
  simp only [rulesIdentifier,List.mem_singleton] at mem
  cases mem
  cases sub with
  | token _ nd => cases nd; cases done; exact ⟨_,rfl⟩

/-- A BindingIdentifier always consumes one token. This includes its
two explicit keyword alternatives, regardless of their later legality. -/
theorem binding_length (d : Derivation c (productions c) ρ (.call .BindingIdentifier args :: atoms) ts rest) :
    ∃ t tail, ts = t :: tail ∧ Nonempty (Derivation c (productions c) ρ atoms tail rest) := by
  obtain ⟨r,rule,_,⟨sub⟩,next⟩ := cut d
  change r ∈ rulesBindingIdentifier at rule
  simp only [rulesBindingIdentifier,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl
  · obtain ⟨t,eq⟩ := extent sub
    exact ⟨t,_,eq,next⟩
  all_goals cases sub with | word _ nd => cases nd; exact ⟨_,_,rfl,next⟩

/-- Identifier tokens, including escaped identifiers, cannot start
with either pattern opener. -/
def Plain (t : Token) : Prop :=
  ∃ p more, t.text = p :: more ∧ 91 ≠ p.val ∧ 123 ≠ p.val

private theorem immediate (d : Derivation c (productions c) ρ
    [.call .BindingRestElement args,.word [93]] ts rest)
    (shape : ts = dots :: id :: tail) (simple : Plain id) :
    ∃ last, tail = last :: rest ∧ last.text.map Fin.val = [93] := by
  obtain ⟨r,rule,_,⟨sub⟩,⟨next⟩⟩ := cut d
  change _ ∈ rulesBindingRestElement at rule
  simp only [rulesBindingRestElement,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases sub with
    | word _ name =>
      obtain ⟨_,_,h,⟨stop⟩⟩ := binding_length name
      cases shape
      cases h
      cases stop
      cases next with | word word endArray => cases endArray; exact ⟨_,rfl,word⟩
  · cases sub with
    | word _ nested =>
      cases shape
      obtain ⟨p,_,eq,arr,obj⟩ := simple
      have blocked : ParseFailure.Closed c [.BindingPattern,.ArrayBindingPattern,.ObjectBindingPattern] p := by
        have a : (91 != p.val) = true := bne_iff_ne.mpr arr
        have b : (123 != p.val) = true := bne_iff_ne.mpr obj
        change (true && true && true) && (((91 != p.val) && ((91 != p.val) && ((91 != p.val) && true))) &&
          (((123 != p.val) && ((123 != p.val) && ((123 != p.val) && ((123 != p.val) && true)))) && true))
        rw [a,b]; rfl
      exact (ParseFailure.Closed.noStart blocked nested rfl rfl eq).elim

/-- After a first rest binding with an identifier, the
next token has to close the array. No reinterpretation as an ordinary
BindingElementList or Elision can absorb a trailing comma or a default. -/
theorem close_after_rest (d : Derivation c (productions c) ρ [.call .ArrayBindingPattern args] ts rest)
    (shape : ts = lb :: dots :: id :: tail) (spread : dots.text = [46,46,46])
    (simple : Plain id) :
    ∃ last, tail = last :: rest ∧ last.text.map Fin.val = [93] := by
  obtain ⟨r,rule,_,⟨sub⟩,⟨next⟩⟩ := cut d
  cases next
  change _ ∈ rulesArrayBindingPattern at rule
  simp only [rulesArrayBindingPattern,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl
  all_goals cases sub; rename_i h more; cases shape
  case inl.word.refl =>
    cases more with
    | take leading =>
      exact (ParseFailure.Closed.noStart (excludes c) leading rfl rfl spread).elim
    | skip maybe =>
      cases maybe with
      | take rest => exact immediate rest rfl simple
      | skip close =>
        cases close with
        | word token _ => rw [spread] at token; contradiction
  all_goals exact (ParseFailure.Closed.noStart (excludes c) more rfl rfl spread).elim

theorem no_trailing (spread : dots.text = [46,46,46]) (simple : Plain id)
    (a b : Token) (ts : Stream) :
    ¬ Nonempty (Parse c .ArrayBindingPattern args (lb :: dots :: id :: a :: b :: ts)) := by
  rintro ⟨d⟩
  obtain ⟨last,eq,_⟩ := close_after_rest d rfl spread simple
  cases eq

theorem no_binding (openBracket : lb.text = [91])
    (spread : dots.text = [46,46,46]) (simple : Plain id)
    (a b : Token) (ts : Stream) :
    ¬ Nonempty (Parse c .BindingPattern args (lb :: dots :: id :: a :: b :: ts)) := by
  rintro ⟨d⟩
  obtain ⟨r,rule,_,⟨sub⟩,⟨next⟩⟩ := cut d
  cases next
  change _ ∈ rulesBindingPattern at rule
  simp only [rulesBindingPattern,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · have blocked : ParseFailure.Closed c [.ObjectBindingPattern] 91 := by rfl
    exact ParseFailure.Closed.noStart blocked sub rfl rfl openBracket
  · obtain ⟨_,eq,_⟩ := close_after_rest sub rfl spread simple
    cases eq

end Ecma262.Grammar.PatternEarlyAudit
