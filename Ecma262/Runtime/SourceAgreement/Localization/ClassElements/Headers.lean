module

public import Ecma262.Runtime.SourceAgreement.Localization.ClassElements.Cut

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ClassElements
open Grammar Layouts Nesting Enclosure

theorem single (s : Summary 14 0 ts) (one : ts.length = 1) : Header ts := by
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp one
  refine ⟨s.balance,?_⟩
  rintro (_|⟨_,_⟩) u rest eq d bad
  · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    have bound := s.lower [] t [] rfl
    have zero := s.balance
    rw [cons] at zero
    change (physical (label t)).1 + 0 = 0 at zero
    change 14 ≤ 0 * 15 + (physical (label t)).2 at bound
    rcases bad with h|h|h <;> rw [h] at bound zero <;> contradiction
  · simp at eq

theorem property (p : Licensed c .PropertyName env ts rest xs) : Header ts := by
  obtain ⟨row,h,f⟩ := layout rfl p
  have span := p.span
  change row ∈ [[Atom.call .LiteralPropertyName []],
    [.call .ComputedPropertyName [.pass .Yield,.pass .Await]]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · cases f with
    | call s lic tail =>
      cases tail
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
      rw [←span]
      exact single (summary lic s) (lic.width_one rfl)
  · cases f with
    | call s lic tail =>
      cases tail
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
      rw [←span]
      apply Header.group (intact (n := 0) lic s rfl) (summary lic s).balance
      obtain ⟨row,m,sub⟩ := layout s lic
      change row ∈ [[Atom.word [91],.call .AssignmentExpression [.on .In,.pass .Yield,.pass .Await],
        .word [93]]] at m
      obtain rfl := List.mem_singleton.mp m
      obtain ⟨t,_,rfl,lead,_⟩ := Holes.stripWord sub
      intro u tail eq
      obtain rfl := (List.cons.inj (lic.span.trans eq)).1
      simp [Mark,label,lead]

theorem key (p : Licensed c .ClassElementName env ts rest xs) : Header ts := by
  obtain ⟨row,h,f⟩ := layout rfl p
  have span := p.span
  change row ∈ [[Atom.call .PropertyName [.pass .Yield,.pass .Await]],
    [.token .PrivateIdentifier []]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · cases f with
    | call s lic tail =>
      cases tail
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
      rw [←span]
      exact property lic
  · cases f with
    | token tail =>
      cases tail
      exact single (summary p rfl) (by rw [← span]; rfl)

private theorem framed (left right : Token) (ts : Stream)
    (opening : (stamp left).1 = 1) (close : (stamp right).1 = -1)
    (inside : Nonnegative ts) (zero : depth ts = 0) :
    Whole (left :: (ts ++ [right])) ∧ depth (left :: (ts ++ [right])) = 0 := by
  constructor
  · apply pair opening
    apply inside.append _ zero
    rintro (_|⟨_,_⟩) _ _ eq
    · exact Int.le_refl _
    · simp at eq
  · rw [cons,opening,add,zero,cons,close];rfl

theorem parameters (left right : Token) (ts : Stream)
    (opening : label left = [40]) (close : label right = [41])
    (inside : Nonnegative ts) (zero : depth ts = 0) :
    Header (left :: (ts ++ [right])) := by
  obtain ⟨whole,d⟩ := framed left right ts
    (by change (physical (label left)).1 = _;rw [opening];rfl)
    (by change (physical (label right)).1 = _;rw [close];rfl) inside zero
  apply Header.group whole d
  intro t tail eq
  obtain rfl := (List.cons.inj eq).1
  simp [Mark,opening]

theorem body (left right : Token) (ts : Stream)
    (opening : label left = [123]) (close : label right = [125])
    (inside : Nonnegative ts) (zero : depth ts = 0) :
    Cut (left :: (ts ++ [right])) := by
  obtain ⟨whole,d⟩ := framed left right ts
    (by change (physical (label left)).1 = _;rw [opening];rfl)
    (by change (physical (label right)).1 = _;rw [close];rfl) inside zero
  exact ⟨[],_,_,rfl,.empty,.block opening whole d⟩

end Ecma262.Runtime.SourceAgreement.Localization.ClassElements
