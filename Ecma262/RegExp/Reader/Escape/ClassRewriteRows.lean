module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteScan

@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

/-- Keep each compiler operand the enclosing production can observe. A
class escape remains syntactically identical, since its set description
keeps the full syntax node. -/
def ShapeEq (x y : Node) := (describeSet x).val = (describeSet y).val

structure Point (x y : Node) : Prop where
  shape : ShapeEq x y
  value : characterValue x = characterValue y
  cls : isCharacterClass x = isCharacterClass y
  fixed : isCharacterClass x = true → x = y

def Observed (nt : NT) (x y : Node) : Prop :=
  match nt with
  | .CharacterClass => ∀ a b e, Edit (.production .Atom a e [x]) (.production .Atom b e [y])
  | .ClassAtom | .ClassAtomNoDash => Point x y
  | .ClassSetCharacter => Point x y ∧ compileClassSetString x = compileClassSetString y
  | .ClassString | .NonEmptyClassString => compileClassSetString x = compileClassSetString y
  | _ => ShapeEq x y

structure Same (nt : NT) (x y : Node) : Prop extends Safe x y where
  may : mayContainStrings x = mayContainStrings y
  obs : Observed nt x y

theorem Same.fixed (nt : NT) (ne : nt ≠ .CharacterClass) (x : Node) : Same nt x x := by
  have point : Point x x := ⟨rfl,rfl,rfl,fun _ => rfl⟩
  refine ⟨.fixed _,rfl,?_⟩
  unfold Observed
  split <;> first | contradiction | rfl | exact point | exact ⟨point,rfl⟩

inductive ClassRow : List Atom → List Node → List Node → Prop
| nil : ClassRow [] [] []
| call {nt args s t e cs ds rest ns ms} :
    Same nt (.production nt s e cs) (.production nt t e ds) →
    ClassRow rest ns ms → ClassRow (.call nt args :: rest)
      (.production nt s e cs :: ns) (.production nt t e ds :: ms)
| chars {text ts rest ns ms} :
    ClassRow rest ns ms → ClassRow (.chars text :: rest) (.terminal ts :: ns) (.terminal ts :: ms)
| look {v l rest ns ms} : ClassRow rest ns ms → ClassRow (.look v l :: rest) ns ms
| skip {a rest ns ms} : ClassRow rest ns ms → ClassRow (.opt a :: rest) ns ms
| take {a rest ns ms} : ClassRow (a :: rest) ns ms → ClassRow (.opt a :: rest) ns ms

theorem ClassRow.safe (h : ClassRow body xs ys) : Pairs Safe xs ys := by
  induction h with
  | nil => exact .nil
  | call a _ ih => exact .cons a.toSafe ih
  | chars _ ih => exact .cons (.fixed _) ih
  | look _ ih | take _ ih | skip _ ih => exact ih

theorem ClassRow.may (h : ClassRow body xs ys) :
    xs.map mayContainStrings = ys.map mayContainStrings := by
  induction h with
  | nil => rfl
  | call a _ ih => rw [List.map_cons,List.map_cons,a.may,ih]
  | chars _ ih => rw [List.map_cons,List.map_cons,ih]
  | look _ ih | take _ ih | skip _ ih => exact ih

theorem ClassRow.sound (h : ClassRow body xs ys) (ng : nt ≠ .GroupSpecifier)
    (cap : isCapturingGroup (.production nt ts ρ xs) = isCapturingGroup (.production nt us ρ ys))
    (valid : ∀ a v old new n,
      validPatternNode a v old n (.production nt ts ρ xs) =
      validPatternNode a v new n (.production nt us ρ ys))
    (strings : mayContainStrings (.production nt ts ρ xs) = mayContainStrings (.production nt us ρ ys))
    (eq : Observed nt (.production nt ts ρ xs) (.production nt us ρ ys)) :
    Same nt (.production nt ts ρ xs) (.production nt us ρ ys) :=
  ⟨.node ng h.safe cap valid,strings,eq⟩

theorem ShapeEq.eq (h : ShapeEq x y) : (describeSet x).val = (describeSet y).val := h

theorem Same.shape (h : Same nt x y)
    (kind : Observed nt x y = ShapeEq x y) : (describeSet x).val = (describeSet y).val := by
  have obs := h.obs; rw [kind] at obs; exact obs

end Ecma262.RegExp.Reader.ClassRewrite
