module

public import Ecma262.Grammar.ASI.Prefix
public import Ecma262.Grammar.Chart.Prefix.Graph
public import Ecma262.Grammar.Chart.Requests

@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix
open ASI

deriving instance Hashable for Param
deriving instance DecidableEq, Hashable for Class
deriving instance DecidableEq, Hashable for Argument
deriving instance DecidableEq, Hashable for Look
deriving instance DecidableEq, Hashable for Atom
deriving instance Hashable for SemicolonRole

local instance : DecidableEq Env := decideEnv

local instance : DecidableEq Stream :=
  fun a b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b
    (fun _ => inferInstanceAs (Decidable (a = b)))

structure Point where
  env : Env
  parent : SemicolonRole
  body : List Atom
  before : Stream
  gap : Option Bool
  deriving DecidableEq

/-- Hash the position by history length. Equality still checks all
tokens including line breaks and leading trivia. The visited set is
never iterated, so bucket order cannot reorder the search. -/
instance : Hashable Point where
  hash p := mixHash (hashFlags p.env) (hash (p.parent,p.body,p.before.length,p.gap))

abbrev Filter := SemicolonRole → Option NT → Bool

def permitsGap (needed : Option Bool) (actual : Bool) : Bool :=
  needed.all (· == actual)

inductive Hit (c : Config) (t : Token) (test : Filter) : Point → Prop where
  | word (matchesWord : t.text.map Fin.val = spelling')
      (accepted : test parent none) (gap : permitsGap want false) :
      Hit c t test ⟨ρ,parent,.word spelling' :: body,[],want⟩
  | token (lex : Derives c ρ [.call nt args] (input t.text) [])
      (accepted : test parent (some nt)) (gap : permitsGap want false) :
      Hit c t test ⟨ρ,parent,.token nt args :: body,[],want⟩

inductive Edge (c : Config) (t : Token) (rest : Stream) : Point → Point → Prop where
  | prior (past : Derives c ρ [a] (part ++ (suffix ++ t :: rest)) (suffix ++ t :: rest)) :
      Edge c t rest ⟨ρ,parent,a :: body,part ++ suffix,want⟩ ⟨ρ,parent,body,suffix,want⟩
  | take : Edge c t rest ⟨ρ,parent,.opt a :: body,before,want⟩ ⟨ρ,parent,[a],before,want⟩
  | call (rule : r ∈ productions c nt)
      (enabled : ∀ p b, (p,b) ∈ r.conditions → bindArgs c ρ args p = b)
      (check : acceptsPrefix c (bindArgs c ρ args) r before t rest) :
      Edge c t rest ⟨ρ,parent,.call nt args :: body,before,want⟩
        ⟨bindArgs c ρ args,childRole parent nt,r.rhs,before,want⟩
  | restricted (gap : permitsGap want true) :
      Edge c t rest ⟨ρ,parent,.noLT :: a :: body,[],want⟩ ⟨ρ,parent,[a],[],some false⟩

abbrev Path (c : Config) (t : Token) (rest : Stream) (test : Filter) :=
  Graph.Path (Edge c t rest) (Hit c t test)

variable {c : Config} {t : Token} {rest : Stream} {test : Filter}

def Reached (c : Config) (t : Token) (rest : Stream) (test : Filter) (x : Point) : Prop :=
  ∃ role gap kind, Reaches c t rest x.env x.parent x.body x.before role gap kind ∧
    test role kind = true ∧ permitsGap x.gap gap = true

/-- The grammar terminal may be a new token while the derivations
for its left siblings still observe the input at the current cursor. -/
theorem observed_iff {x : Point} {seen : Token} :
    Graph.Path (Edge c seen rest) (Hit c t test) x ↔
    ∃ role gap kind, ReachesWith c t rest seen x.env x.parent x.body x.before role gap kind ∧
      test role kind = true ∧ permitsGap x.gap gap = true := by
  constructor
  · intro path
    induction path with
    | found h =>
      cases h with
      | word m a g => exact ⟨_,_,_,.word m,a,g⟩
      | token m a g => exact ⟨_,_,_,.token m,a,g⟩
    | next move _ ih =>
      obtain ⟨role,gap,kind,proof,ok,g⟩ := ih
      cases move with
      | prior past => exact ⟨_,_,_,.prior past proof,ok,g⟩
      | take => exact ⟨_,_,_,.take proof,ok,g⟩
      | call rule enabled check => exact ⟨_,_,_,.call rule enabled check proof,ok,g⟩
      | restricted required =>
        cases gap
        · exact ⟨_,_,_,.restricted proof,ok,required⟩
        · contradiction
  · cases x with
    | mk env parent body before want =>
      rintro ⟨role,gap,kind,proof,ok,g⟩
      change ReachesWith c t rest seen env parent body before role gap kind at proof
      change permitsGap want gap = true at g
      induction proof generalizing want with
      | word m => exact .found (.word m ok g)
      | token lex => exact .found (.token lex ok g)
      | prior past _ ih => exact .next (.prior past) (ih _ ok g)
      | take _ ih => exact .next .take (ih _ ok g)
      | call rule enabled check _ ih => exact .next (.call rule enabled check) (ih _ ok g)
      | restricted _ ih => exact .next (.restricted g) (ih (some false) ok rfl)

theorem path_iff {x : Point} : Path c t rest test x ↔ Reached c t rest test x :=
  observed_iff

end Ecma262.Grammar.Chart.Prefix
