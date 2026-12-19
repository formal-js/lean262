module

public import Ecma262.Runtime.LocaleStringPolicy
public import Ecma262.Runtime.CaseMapping
public import Ecma262.Runtime.Normalization
public import Ecma262.Runtime.SortPolicy
public import Ecma262.RegExp.Property.Binary

@[expose] public section

namespace Ecma262.Runtime
namespace LocaleString

/-- Canonical decomposition as a sequence of code points. Intermediate
decompositions need not fit the maximum length of an ECMAScript String. -/
def nfd (s : JSString) : List CodePoint :=
  Normalization.normalizePoints .nfd (UTF16.stringToCodePoints s)

def equivalent (x y : JSString) : Prop := nfd x = nfd y

def weights (policy : LocaleStringPolicy) (s : JSString) := policy.sortKey (nfd s)

def compareKeys (a b : List Nat) (m : LocaleMagnitude) (negativeTie : Bool) : Number :=
  if a < b then m.signed true
  else if b < a then m.signed false
  else .finite negativeTie 0

def collate (policy : LocaleStringPolicy) (x y : JSString) : Number :=
  compareKeys (weights policy x) (weights policy y) (policy.magnitude x y)
    (if nfd x = nfd y then false else policy.negativeTie x y)

theorem canonical_zero (policy : LocaleStringPolicy) (x y : JSString) (h : equivalent x y) :
    collate policy x y = .zero := by
  unfold equivalent at h
  simp only [collate,weights,h,compareKeys,List.lt_irrefl,↓reduceIte]
  rfl

theorem signed_facts (m : LocaleMagnitude) (s : Bool) :
    m.signed s ≠ .nan ∧ ¬ Sort.zero (m.signed s) ∧
    (Sort.neg (m.signed s) ↔ s = true) ∧ (Sort.pos (m.signed s) ↔ s = false) := by
  cases m with
  | infinity => unfold Sort.zero Sort.neg Sort.pos; cases s <;> decide
  | finite m nz =>
    have pos := Number.ticks_positive m nz
    have ticks0 : Number.ticks 0 = 0 := rfl
    cases s <;> simp [LocaleMagnitude.signed,Sort.neg,Sort.pos,Sort.zero,Number.isZero,
      Number.lessThan,Number.zero,Number.signed,ticks0,nz] <;> omega

structure Facts (x y : List Nat) (n : Number) : Prop where
  number : n ≠ .nan
  eq : Sort.zero n ↔ x = y
  lt : Sort.neg n ↔ x < y
  gt : Sort.pos n ↔ y < x

theorem key_facts (x y : List Nat) (m : LocaleMagnitude) (s : Bool) :
    Facts x y (compareKeys x y m s) := by
  unfold compareKeys
  split
  next less =>
    obtain ⟨number,nz,neg,pos⟩ := signed_facts m true
    have ne : x ≠ y := fun h => List.lt_irrefl y (h ▸ less)
    have gt := List.lt_asymm less
    exact ⟨number, by simp [ne,nz], by simp [less,neg], by simp [gt,pos]⟩
  next ge =>
    split
    next more =>
      obtain ⟨number,nz,neg,pos⟩ := signed_facts m false
      have ne : x ≠ y := fun h => List.lt_irrefl x (h ▸ more)
      exact ⟨number, by simp [ne,nz], by simp [ge,neg], by simp [more,pos]⟩
    next le =>
      have same : x = y := List.le_antisymm le ge
      have notNeg : ¬ Sort.neg (.finite s 0) := by unfold Sort.neg; cases s <;> decide
      have notPos : ¬ Sort.pos (.finite s 0) := by unfold Sort.pos; cases s <;> decide
      exact ⟨by simp, iff_of_true rfl same, iff_of_false notNeg ge, iff_of_false notPos le⟩

theorem facts (p : LocaleStringPolicy) (x y : JSString) :
    Facts (weights p x) (weights p y) (collate p x y) :=
  key_facts _ _ _ _

theorem total (p : LocaleStringPolicy) (x y : JSString) :
    Sort.neg (collate p x y) ∨ Sort.zero (collate p x y) ∨ Sort.pos (collate p x y) := by
  rw [(facts p x y).lt,(facts p x y).eq,(facts p x y).gt]
  rcases List.le_total (weights p x) (weights p y) with le | ge
  · exact (List.le_iff_lt_or_eq.mp le).imp_right Or.inl
  · rcases List.le_iff_lt_or_eq.mp ge with gt | eq
    · exact .inr (.inr gt)
    · exact .inr (.inl eq.symm)

open Grammar.Normalization (ccc)

/-- Unicode 18 §3.13.1, Table 3-17. After_I and After_Soft_Dotted scan
backwards. Before_Dot and More_Above scan forwards. Between the matching
point and the current one, both starters and class 230 block the search. -/
def context (matchesPoint : CodePoint → Bool) : List CodePoint → Bool
  | [] => false
  | p :: ps =>
    if matchesPoint p then true
    else if ccc p = 0 ∨ ccc p = 230 then false
    else context matchesPoint ps

def softDotted (p : CodePoint) : Bool :=
  let table := RegExp.Property.Data.binary (RegExp.Property.Data.spelling "Soft_Dotted")
  table.get (by decide +kernel) p.val

/-- The tr and az conditional entries of SpecialCasing.txt. -/
def turkic (upper : Bool) : LocaleCaseRule := fun prior p following =>
  if upper then
    if p = 0x69 then some [0x130] else none
  else if p = 0x130 then some [0x69]
  else if p = 0x307 ∧ context (· == 0x49) prior then some []
  else if p = 0x49 ∧ !context (· == 0x307) following then some [0x131]
  else none

/-- The lt conditional entries of SpecialCasing.txt. -/
def lithuanian (upper : Bool) : LocaleCaseRule := fun prior p following =>
  if upper then
    if p = 0x307 ∧ context softDotted prior then some [] else none
  else if p = 0xcc then some [0x69,0x307,0x300]
  else if p = 0xcd then some [0x69,0x307,0x301]
  else if p = 0x128 then some [0x69,0x307,0x303]
  else if context (fun q => ccc q == 230) following then
    if p = 0x49 then some [0x69,0x307]
    else if p = 0x4a then some [0x6a,0x307]
    else if p = 0x12e then some [0x12f,0x307]
    else none
  else none

def rule (upper : Bool) : LocaleCasing → LocaleCaseRule
  | .root => fun _ _ _ => none
  | .turkic => turkic upper
  | .lithuanian => lithuanian upper
  | .tailored lo hi => if upper then hi else lo

def defaultAt (upper : Bool) (prior : List CodePoint) (p : CodePoint)
    (following : List CodePoint) : List CodePoint :=
  if upper then Grammar.CaseMapping.upper p
  else DefaultCase.lowerAt (DefaultCase.nearestCased prior) p following

/-- All language and default rules inspect the original text. Prior is in
reverse input order, even after an expansion or deletion in the output. -/
def convert (upper : Bool) (casing : LocaleCasing) (prior : List CodePoint) :
    List CodePoint → List CodePoint
  | [] => []
  | p :: ps =>
    (rule upper casing prior p ps).getD (defaultAt upper prior p ps) ++
      convert upper casing (p :: prior) ps

def caseUnits (upper : Bool) (casing : LocaleCasing) (s : JSString) : Units :=
  (convert upper casing [] (UTF16.stringToCodePoints s)).flatMap UTF16.encode

theorem default_where_no_rule {upper casing prior p ps}
    (noneApplies : rule upper casing prior p ps = none) :
    convert upper casing prior (p :: ps) =
      defaultAt upper prior p ps ++ convert upper casing (p :: prior) ps := by
  rw [convert,noneApplies]; rfl

theorem root_lower (xs prior : List CodePoint) :
    convert false .root prior xs = DefaultCase.lowerFrom (DefaultCase.nearestCased prior) xs := by
  induction xs generalizing prior with
  | nil => rfl
  | cons p ps ih =>
    rw [convert,DefaultCase.lowerFrom,ih]
    rfl

theorem root_upper (xs prior : List CodePoint) :
    convert true .root prior xs = xs.flatMap Grammar.CaseMapping.upper := by
  induction xs generalizing prior with
  | nil => rfl
  | cons p ps ih =>
    rw [convert,List.flatMap_cons,ih]
    rfl

/-- With the default code point weights, there are no ties beyond Unicode
canonical equivalence. Compatibility decomposition is deliberately excluded. -/
theorem default_ties (x y : JSString) :
    Sort.zero (collate {} x y) ↔ equivalent x y := by
  rw [(facts {} x y).eq]
  exact List.map_inj_right (f := Fin.val) (fun _ _ => Fin.ext)

theorem canonical_substitution (p : LocaleStringPolicy) (x x' y y' : JSString)
    (hx : equivalent x x') (hy : equivalent y y') :
    (Sort.neg (collate p x y) ↔ Sort.neg (collate p x' y')) ∧
    (Sort.zero (collate p x y) ↔ Sort.zero (collate p x' y')) ∧
    (Sort.pos (collate p x y) ↔ Sort.pos (collate p x' y')) := by
  unfold equivalent at hx hy
  simp only [(facts p x y).lt,(facts p x y).eq,(facts p x y).gt,
    (facts p x' y').lt,(facts p x' y').eq,(facts p x' y').gt,weights,hx,hy,iff_self,and_self]

end LocaleString

def localeCompare (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  let x ← StringFn.coerce r recv
  let y ← interpret (toJSString r.options (argument args 0))
  return .number (LocaleString.collate r.localeStringPolicy x y)

def toLocaleLowerCase (r : Realm) (recv : Value) (_args : List Value) : Program Value := do
  let s ← StringFn.coerce r recv
  return .string (← buildString (LocaleString.caseUnits false r.localeStringPolicy.casing s))

def toLocaleUpperCase (r : Realm) (recv : Value) (_args : List Value) : Program Value := do
  let s ← StringFn.coerce r recv
  return .string (← buildString (LocaleString.caseUnits true r.localeStringPolicy.casing s))

namespace LocaleString

/-- View this method as the two-argument comparator specified by ECMA-262.
The first argument is the receiver. -/
def observe (r : Realm) (reserved : List Value) : Sort.Comparison := fun a b => do
  let .number n ← localeCompare r a (b :: reserved) | required none
  return ⟨n,none⟩

theorem on_strings (r : Realm) (reserved : List Value) (x y : JSString) :
    observe r reserved (.string x) (.string y) =
      .done ⟨collate r.localeStringPolicy x y,none⟩ := rfl

theorem laws (p : LocaleStringPolicy) (projectText : Value → JSString) (items : List Value) :
    Sort.Laws items (fun a b => collate p (projectText a) (projectText b)) := by
  constructor
  · intro a _ b _
    exact (facts p _ _).number
  · intro a _
    exact (facts p _ _).eq.mpr rfl
  · intro a _ b _ eq
    exact (facts p _ _).eq.mpr ((facts p _ _).eq.mp eq).symm
  · intro a _ b _ c _ h₁ h₂
    exact (facts p _ _).eq.mpr (((facts p _ _).eq.mp h₁).trans ((facts p _ _).eq.mp h₂))
  · intro a _ b _ c _ h₁ h₂
    exact (facts p _ _).lt.mpr (List.lt_trans ((facts p _ _).lt.mp h₁) ((facts p _ _).lt.mp h₂))
  · intro a _ b _ c _ h₁ h₂
    exact (facts p _ _).gt.mpr (List.lt_trans ((facts p _ _).gt.mp h₂) ((facts p _ _).gt.mp h₁))

/-- A single table works for every finite selection of Strings, in every
heap and for every target. The extension outside the set of String values
is irrelevant. The comparison on actual Strings emits no heap commands. -/
theorem consistent (r : Realm) (reserved : List Value) :
    ∃ table, ∀ (δ : Dispatch) (obj : ObjectId) (items : List JSString) (start : Heap),
      Sort.Consistent δ obj (observe r reserved) (items.map Value.string) start table := by
  let text : Value → JSString := fun v => match v with | .string s => s | _ => JSString.empty
  refine ⟨fun a b => collate r.localeStringPolicy (text a) (text b), ?_⟩
  intro δ obj items start
  constructor
  · constructor
    · exact laws r.localeStringPolicy text _
    · intro h _ x hx y hy after result run
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      rw [on_strings] at run
      cases run
      exact ⟨_,rfl,rfl⟩
    · intro h _ x hx y hy target _ after result report
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      rw [on_strings] at report
      cases report
  · intro h _ x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    rw [on_strings]
    exact ⟨_,_,.done⟩

end LocaleString
end Ecma262.Runtime
