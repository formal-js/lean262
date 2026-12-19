module

public import Ecma262.Runtime.SourceAgreement.Localization.Integer

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Numerals
open Grammar Lexical

def Before (P : Nat → Prop) (a b : List Nat) :=
  (∀ d ∈ a, P d) ∧ (∀ d tail, b = d :: tail → ¬P d)

theorem Before.unique {P : Nat → Prop} (h : Before P a b) (k : Before P x y)
    (eq : a ++ b = x ++ y) : a = x ∧ b = y := by
  rcases List.append_eq_append_iff.mp eq with ⟨t,rfl,hb⟩|⟨t,rfl,hy⟩
  · cases t with
    | nil => simp [hb]
    | cons d rest => exact (h.2 d _ hb (k.1 d (by simp))).elim
  · cases t with
    | nil => simp [hy]
    | cons d rest => exact (k.2 d _ hy (h.1 d (by simp))).elim

def mantCode (n : Nat) := decCode n ∨ n = 46
def numericCode (n : Nat) := mantCode n ∨ n = 69 ∨ n = 101 ∨ n = 43 ∨ n = 45
def decimalWord (ds : List Nat) := ∀ d ∈ ds, numericCode d

private def signedTree (ds : List Nat) :=
  if ds.head? = some 43 ∨ ds.head? = some 45 then
    literal (ds.take 1) :: decimals ds.tail
  else decimals ds

private theorem withSign (n : Nat) (ok : n = 43 ∨ n = 45) (h : Digits .dec ds xs) :
    decimalWord (n :: ds) ∧
      literal [n] :: [make .DecimalDigits sep ds xs] = signedTree (n :: ds) := by
  constructor
  · intro d m
    rcases List.mem_cons.mp m with rfl|k
    · exact .inr (.inr (.inr ok))
    exact .inl (.inl (h.decLetters d k))
  · simp [signedTree,h.nodes,ok]

private theorem signed (h : Read c .SignedInteger sep ds xs) :
    decimalWord ds ∧ xs = signedTree ds := by
  obtain ⟨r,m,b⟩ := h.row
  change r ∈ rulesSignedInteger at m
  simp only [rulesSignedInteger,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨_,rfl,t⟩ := b.only (passed c)
    have d := digits .dec t
    refine ⟨fun p k => .inl (.inl (d.decLetters p k)),?_⟩
    obtain ⟨p,_,rfl,ok⟩ := d.first
    unfold Dig at ok
    simp [signedTree,d.nodes,show p ≠ 43 by omega,show p ≠ 45 by omega]
  · obtain ⟨_,_,rfl,rfl,rest⟩ := b.chars
    obtain ⟨_,rfl,t⟩ := rest.only (passed c)
    exact withSign 43 (.inl rfl) (digits .dec t)
  · obtain ⟨_,_,rfl,rfl,rest⟩ := b.chars
    obtain ⟨_,rfl,t⟩ := rest.only (passed c)
    exact withSign 45 (.inr rfl) (digits .dec t)

private def expTree : List Nat → List Node
  | [] => []
  | d :: ds => [make .ExponentPart sep (d :: ds)
      [unit .ExponentIndicator d,make .SignedInteger sep ds (signedTree ds)]]

structure OptionalExponent (ds : List Nat) (xs : List Node) : Prop where
  start : ∀ d tail, ds = d :: tail → d = 101 ∨ d = 69
  alphabet : decimalWord ds
  shape : xs = expTree ds

theorem exponential (h : Body c clear [.opt (.call .ExponentPart [.on .Sep])] ds xs) :
    OptionalExponent ds xs := by
  rcases h.opt with none|some
  · obtain ⟨rfl,rfl⟩ := none.done
    exact ⟨by simp,by simp [decimalWord],rfl⟩
  obtain ⟨_,rfl,t⟩ := some.only (enabled ..)
  obtain ⟨r,m,b⟩ := t.row
  change r ∈ rulesExponentPart at m
  cases List.mem_singleton.mp m
  obtain ⟨d,mem,_,_,rfl,rfl,rest⟩ := b.glyph (exponentTable c)
  obtain ⟨_,rfl,k⟩ := rest.only (passed c)
  obtain ⟨word,rfl⟩ := signed k
  simp at mem
  refine ⟨fun _ _ eq => (List.cons.inj eq).1 ▸ mem,?_,rfl⟩
  intro p inside
  rcases List.mem_cons.mp inside with rfl|l
  · rcases mem with rfl|rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inl rfl)
  · exact word p l

def optWhole (a : List Nat) (xs : List Node) :=
  (a = [] ∧ xs = []) ∨ ∃ sub, xs = [make .DecimalIntegerLiteral clear a sub] ∧ Whole a sub

def optFraction (a : List Nat) (xs : List Node) :=
  (a = [] ∧ xs = []) ∨ ∃ tail, a = 46 :: tail ∧ letters tail ∧ xs = literal [46] :: decimals tail

structure Mantissa (a : List Nat) (xs : List Node) : Prop where
  parts : ∃ l r p q, a = l ++ r ∧ xs = p ++ q ∧ optWhole l p ∧ optFraction r q

structure Decimal (ds : List Nat) (xs : List Node) : Prop where
  parts : ∃ a b p q, ds = a ++ b ∧ xs = p ++ q ∧ Mantissa a p ∧ OptionalExponent b q

private theorem fraction (h : Body c clear [.call .DecimalDigits [.on .Sep],
      .opt (.call .ExponentPart [.on .Sep])] ds xs) :
    ∃ a b p q, 46 :: ds = a ++ b ∧ literal [46] :: xs = p ++ q ∧
      optFraction a p ∧ OptionalExponent b q := by
  obtain ⟨a,b,sub,ys,rfl,rfl,part,tail⟩ := h.call (enabled ..)
  have d := digits .dec part
  exact ⟨46 :: a,b,[literal [46],make .DecimalDigits sep a sub],ys,rfl,rfl,
    .inr ⟨_,rfl,d.decLetters,by rw [d.nodes]⟩,exponential tail⟩

theorem decimalShape (h : Read c .DecimalLiteral clear ds xs) : Decimal ds xs := by
  obtain ⟨r,m,b⟩ := h.row
  change r ∈ rulesDecimalLiteral at m
  simp only [rulesDecimalLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨a,_,sub,_,rfl,rfl,k,t⟩ := b.call (noArgs ..)
    obtain ⟨tail,ys,rfl,rfl,more⟩ := t.chars
    have checked : optWhole a [make .DecimalIntegerLiteral clear a sub] := .inr ⟨_,rfl,whole k⟩
    rcases more.opt with absent|present
    · exact ⟨a ++ [46],tail,[make .DecimalIntegerLiteral clear a sub,literal [46]],ys,
        (List.append_assoc ..).symm,rfl,⟨a,[46],[_],[_],rfl,rfl,checked,
          .inr ⟨[],rfl,by simp [letters],rfl⟩⟩,exponential absent⟩
    · obtain ⟨i,j,u,v,l,s,f,e⟩ := fraction present
      refine ⟨a ++ i,j,make .DecimalIntegerLiteral clear a sub :: u,v,?_,?_,
        ⟨a,i,[_],u,rfl,rfl,checked,f⟩,e⟩
      · simp [l]
      · simp [s]
  · obtain ⟨_,_,rfl,rfl,d⟩ := b.chars
    obtain ⟨i,j,u,v,l,s,f,e⟩ := fraction d
    exact ⟨i,j,u,v,l,s,⟨[],i,[],u,rfl,rfl,.inl ⟨rfl,rfl⟩,f⟩,e⟩
  · obtain ⟨a,ending,sub,ys,rfl,rfl,k,t⟩ := b.call (noArgs ..)
    exact ⟨a,ending,[make .DecimalIntegerLiteral clear a sub],ys,rfl,rfl,
      ⟨a,[],[_],[],(List.append_nil _).symm,rfl,.inr ⟨_,rfl,whole k⟩,.inl ⟨rfl,rfl⟩⟩,exponential t⟩


theorem optWhole.letters (h : optWhole ds xs) : Numerals.letters ds := by
  rcases h with ⟨rfl,_⟩|⟨_,_,k⟩
  · simp [Numerals.letters]
  · exact k.symbols

theorem optWhole.same (h : optWhole ds xs) (k : optWhole ds ys) : xs = ys := by
  rcases h with ⟨rfl,rfl⟩|⟨_,rfl,a⟩ <;> rcases k with ⟨eq,rfl⟩|⟨_,rfl,b⟩
  · rfl
  · exact (b.ne rfl).elim
  · exact (a.ne eq).elim
  · rw [a.shape,b.shape]

theorem optFraction.same (h : optFraction ds xs) (k : optFraction ds ys) : xs = ys := by
  rcases h with ⟨rfl,rfl⟩|⟨_,rfl,_,rfl⟩ <;> rcases k with ⟨eq,rfl⟩|⟨_,eq,_,rfl⟩ <;>
    cases eq <;> rfl

theorem fractionBefore (a : optWhole x xs) (b : optFraction y ys) : Before decCode x y := by
  refine ⟨a.letters,?_⟩
  intro d tail eq
  rcases b with ⟨rfl,_⟩|⟨_,rfl,_⟩ <;> cases eq
  unfold decCode Dig
  omega

theorem Mantissa.same (h : Mantissa ds xs) (k : Mantissa ds ys) : xs = ys := by
  obtain ⟨_,_,_,_,rfl,rfl,a,b⟩ := h.parts
  obtain ⟨_,_,_,_,eq,rfl,x,y⟩ := k.parts
  obtain ⟨rfl,rfl⟩ := (fractionBefore a b).unique (fractionBefore x y) eq
  rw [a.same x,b.same y]

theorem Mantissa.codes (h : Mantissa ds xs) : ∀ d ∈ ds, mantCode d := by
  obtain ⟨_,_,_,_,rfl,_,a,b⟩ := h.parts
  intro d m
  rcases List.mem_append.mp m with l|r
  · exact .inl (a.letters _ l)
  rcases b with ⟨rfl,_⟩|⟨_,rfl,ok,_⟩
  · contradiction
  exact (List.mem_cons.mp r).symm.imp (ok d) id

theorem expBefore (a : Mantissa x xs) (b : OptionalExponent y ys) :
    Before mantCode x y := by
  refine ⟨a.codes,?_⟩
  intro d tail eq
  have := b.start d tail eq
  unfold mantCode decCode Dig
  omega

theorem Decimal.same (h : Decimal ds xs) (k : Decimal ds ys) : xs = ys := by
  obtain ⟨_,_,_,_,rfl,rfl,a,b⟩ := h.parts
  obtain ⟨_,_,_,_,eq,rfl,x,y⟩ := k.parts
  obtain ⟨rfl,rfl⟩ := (expBefore a b).unique (expBefore x y) eq
  rw [a.same x,b.shape,y.shape]

theorem Decimal.codes (h : Decimal ds xs) : decimalWord ds := by
  obtain ⟨_,_,_,_,rfl,_,a,b⟩ := h.parts
  intro d m
  rcases List.mem_append.mp m with l|r
  · exact .inl (a.codes d l)
  · exact b.alphabet d r

theorem Decimal.noLegacy (h : Decimal (48 :: ds) xs) (ne : ds ≠ []) (ok : Oct ds) : False := by
  have valid : Oct (48 :: ds) := by
    intro d m
    rcases List.mem_cons.mp m with rfl|m
    · decide
    exact ok d m
  obtain ⟨a,b,_,_,eq,_,m,e⟩ := h.parts
  have empty : b = [] := by
    cases b with
    | nil => rfl
    | cons d tail =>
      have head := e.start d tail rfl
      have := valid d (by rw [eq];simp)
      omega
  subst b
  rw [List.append_nil] at eq
  subst a
  obtain ⟨l,r,_,_,eq,_,first,second⟩ := m.parts
  rcases second with ⟨rfl,_⟩|⟨_,rfl,_⟩
  · rw [List.append_nil] at eq
    subst l
    rcases first with ⟨bad,_⟩|⟨_,_,k⟩
    · contradiction
    exact ne (k.legacy _ rfl valid)
  · have := valid 46 (by rw [eq];simp)
    omega

end Ecma262.Runtime.SourceAgreement.Localization.Numerals
