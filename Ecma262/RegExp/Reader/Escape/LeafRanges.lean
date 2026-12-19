module

public import Ecma262.RegExp.Reader.Escape.LeafPoint

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

def Result (k : Context) (nt : NT) (x : Node) : Prop :=
  match nt with
  | .CharacterEscape | .SourceCharacter | .ClassSetReservedPunctuator => Scalar x
  | .ClassAtom | .ClassAtomNoDash | .ClassEscape => UnitClass k x
  | .ClassSetCharacter => Scalar x ∧ Total k x
  | .ClassString | .NonEmptyClassString => (compileClassSetString x).isSome = true
  | .CharacterClass => ∀ ic, (compileCharacterClass (mode k) ic x k.annex).isSome = true
  | .CharacterClassEscape | .ClassContents | .NonemptyClassRanges | .NonemptyClassRangesNoDash
  | .ClassSetExpression | .ClassUnion | .ClassIntersection | .ClassSubtraction | .ClassSetRange
  | .ClassSetOperand | .NestedClass | .ClassStringDisjunction | .ClassStringDisjunctionContents =>
      Total k x
  | _ => True

/-- The shape information needed by the class compiler. No claims
about compilation of the surrounding regular expression occur here. -/
inductive Parts (k : Context) : List Atom → List Node → Prop
| nil : Parts k [] []
| call {nt args part e cs rest ns} :
    Result k nt (.production nt part e cs) → Parts k rest ns →
    Parts k (.call nt args :: rest) (.production nt part e cs :: ns)
| chars {text ts rest ns} : Parts k rest ns → Parts k (.chars text :: rest) (.terminal ts :: ns)
| char {c ts rest ns} : Parts k rest ns → Parts k (.char c :: rest) (.terminal ts :: ns)
| look {b as rest ns} : Parts k rest ns → Parts k (.look b as :: rest) ns
| skip {a rest ns} : Parts k rest ns → Parts k (.opt a :: rest) ns
| take {a rest ns} : Parts k (a :: rest) ns → Parts k (.opt a :: rest) ns

variable {nt : NT} {c : Config} {ρ : Env} {r : Rule} {k : Context}
    {ts rest part : Grammar.Stream} {body : List Atom} {x y : Node} {xs : List Node}

theorem compile_point (ok : Decoded x) : ((classCharacter (mode k) x).bind
    (fun v => some (CharSet.singleton v))).isSome = true :=
  Leaf.bind (char_value (modeU k) ok) (fun _ => rfl)

theorem scalar_to_class (tag : nt = .ClassAtom ∨ nt = .ClassAtomNoDash ∨ nt = .ClassEscape)
    (ok : Scalar (.production nt ts ρ xs)) : UnitClass k (.production nt ts ρ xs) := by
  refine ⟨fun ic => ?_,fun _ => ok.1⟩
  have no := ok.2
  unfold compileToCharSet compileToCharSetWith
  rw [folded]
  rcases tag with rfl|rfl|rfl <;>
    dsimp only [Node.symbol] <;> rw [ite_eq_right (by simp [no])] <;> exact compile_point ok.1

private theorem dash (tag : nt = .ClassAtom ∨ nt = .ClassEscape) :
    UnitClass k (.production nt ts ρ [.terminal part]) := by
  rcases tag with rfl|rfl
  · exact scalar_to_class (.inl rfl) ⟨⟨45,rfl⟩,rfl⟩
  apply scalar_to_class (.inr (.inr rfl))
  refine ⟨?_,rfl⟩
  change ∃ p : CodePoint, (if spelling ts = [98] then some 8 else some 45) = some p.val
  split
  · exact ⟨8,rfl⟩
  exact ⟨45,rfl⟩

private theorem use_class (node : Node)
    (yes : isCharacterClass node = true) (compiled : Total k node) :
    UnitClass k (.production .ClassEscape ts ρ [node]) := by
  have flag : isCharacterClass (.production .ClassEscape ts ρ [node]) = true := by
    change (false || (isCharacterClass node || false)) = true
    rw [yes];rfl
  refine ⟨?_,by rw [flag];intro h; contradiction⟩
  intro ic
  obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp (compiled ic)
  unfold compileToCharSet compileToCharSetWith
  rw [folded]
  dsimp only [Node.symbol,Node.children]
  rw [ite_eq_left flag]
  change ([compileToCharSet (mode k) ic node k.annex].findSome? id).isSome = true
  rw [e];rfl



private theorem next_unit {sub : NT} {e} {cs : List Node}
    (h : UnitClass k (.production sub part e cs)) :
    UnitClass k (.production .ClassAtom ts ρ [.production sub part e cs]) ∧
    UnitClass k (.production .ClassAtomNoDash ts ρ [.terminal rest,.production sub part e cs]) := by
  let node := Node.production sub part e cs
  have here : UnitClass k node := h
  have eq : isCharacterClass (.production .ClassAtom ts ρ [node]) = isCharacterClass node := by
    change (false || (isCharacterClass node || false)) = _
    simp
  have eq' : isCharacterClass (.production .ClassAtomNoDash ts ρ [.terminal rest,node]) =
      isCharacterClass node := by
    change (false || (false || (isCharacterClass node || false))) = _
    simp
  cases yes : isCharacterClass node with
  | false =>
    have dec := here.2 yes
    exact ⟨scalar_to_class (.inl rfl) ⟨dec,eq.trans yes⟩,
      scalar_to_class (.inr (.inl rfl)) ⟨dec,eq'.trans yes⟩⟩
  | true =>
    rw [yes] at eq eq'
    constructor
    · refine ⟨?_,fun off => Bool.noConfusion (eq.symm.trans off)⟩
      intro ic
      obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp (here.1 ic)
      unfold compileToCharSet compileToCharSetWith
      rw [folded]
      dsimp only [Node.symbol]
      rw [ite_eq_left eq]
      change ([compileToCharSet (mode k) ic node k.annex].findSome? id).isSome = true
      rw [e];rfl
    · refine ⟨?_,fun off => Bool.noConfusion (eq'.symm.trans off)⟩
      intro ic
      obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp (here.1 ic)
      unfold compileToCharSet compileToCharSetWith
      rw [folded]
      dsimp only [Node.symbol]
      rw [ite_eq_left eq']
      change ([none,compileToCharSet (mode k) ic node k.annex].findSome? id).isSome = true
      rw [e];rfl

theorem unit_result (tag : nt = .ClassAtom ∨ nt = .ClassAtomNoDash ∨ nt = .ClassEscape)
    (mem : r ∈ productions {} nt) (cs : Parts k r.rhs xs) :
    UnitClass k (.production nt ts ρ xs) := by
  rcases tag with rfl|rfl|rfl
  · change _ ∈ rulesClassAtom at mem
    rcases List.mem_cons.mp mem with rfl|last
    · cases cs with | chars tail => cases tail;exact dash (.inl rfl)
    cases List.mem_singleton.mp last
    cases cs with | call h tail => cases tail;exact (next_unit (rest := []) h).1
  · change _ ∈ rulesClassAtomNoDash at mem
    rcases List.mem_cons.mp mem with rfl|last
    · cases cs with
      | call h tail =>
        cases tail
        apply scalar_to_class (.inr (.inl rfl))
        exact ⟨h.1,by change (false || (isCharacterClass _ || false)) = false;rw [h.2];rfl⟩
    cases List.mem_singleton.mp last
    cases cs with
    | chars tail =>
      cases tail with | call h last => cases last; exact (next_unit h).2
  change _ ∈ rulesClassEscape at mem
  simp only [rulesClassEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · cases cs with | chars tail => cases tail;exact dash (.inr rfl)
  · cases cs with | chars tail => cases tail;exact dash (.inr rfl)
  · cases cs with | call h tail => cases tail;exact use_class _ rfl h
  cases cs with
  | call h tail =>
    cases tail
    apply scalar_to_class (.inr (.inr rfl))
    exact ⟨h.1,by change (false || (isCharacterClass _ || false)) = false;rw [h.2];rfl⟩

end Ecma262.RegExp.Reader.Leaf
