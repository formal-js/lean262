module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Optional

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar Layouts Categories Nesting Enclosure

def prefixWords : List Word := [optional,newWord,superWord,importWord]

private def good : List Categories.Kind → Bool
  | [] => false
  | x :: _ => !(prefixWords.map kind).contains x

set_option smartUnfolding false
set_option maxRecDepth 8192

private theorem leading (p : Licensed c .PrimaryExpression env ts rest xs) :
    ∃ t tail, ts = t :: tail ∧ spellingOf t ∉ prefixWords := by
  have paths : (rows c .PrimaryExpression).all (fun row => (frontier c 3 row).all good) = true := rfl
  obtain ⟨_,m,h⟩ := layout rfl p
  obtain ⟨ks,mem,tail,e⟩ := path h (p.children rfl) 3
  have test := List.all_eq_true.mp (List.all_eq_true.mp paths _ m) _ mem
  rw [p.span] at e
  cases ks with
  | nil => contradiction
  | cons x ks =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      have same := (List.cons.inj e).1
      cases same
      exact ⟨_,_,rfl,fun bad => Bool.noConfusion (((Bool.not_eq_true' _).mp test).symm.trans
        (List.contains_iff_mem.mpr (List.mem_map_of_mem (f := kind) bad)))⟩

structure Braced (ts : Stream) : Prop where
  parts : ∃ pre t tail, ts = pre ++ t :: tail ∧ spellingOf t = [123] ∧ Piece (t :: tail)

theorem Braced.append (p : Braced ys) (xs : Stream) : Braced (xs ++ ys) := by
  obtain ⟨pre,t,tail,rfl,h,k⟩ := p.parts
  exact ⟨_,_,_,(List.append_assoc _ _ _).symm,h,k⟩

private def enclosed : List Atom → Bool
  | [.word [123],.word [125]] => true
  | [.word [123],.call nt _,.word [125]] => delta nt == 0
  | _ => false

private def closes (nested : NT → Bool) : List Atom → Bool
  | [] => false
  | a :: rest => enclosed (a :: rest) || closes nested rest ||
    match a,rest with
    | .call nt _,[] => nested nt
    | _,_ => false

private theorem braces (p : Fits c env row xs) (h : enclosed row = true) :
    Braced (xs.flatMap Node.span) := by
  unfold enclosed at h
  split at h
  · obtain ⟨a,_,rfl,k,p⟩ := Holes.stripWord p
    obtain ⟨b,_,rfl,l,p⟩ := Holes.stripWord p
    cases p
    have ok : Fits c env [.word [123],.word [125]] [.terminal [a],.terminal [b]] := by
      rw [←k,←l]
      exact .word _ (.word _ .done)
    refine ⟨[],a,[b],rfl,k,⟨Enclosure.whole ok (n := 0) rfl,?_⟩⟩
    rw [cons,cons,stamp,stamp,k,l]
    rfl
  · rename_i nt args
    have whole := Enclosure.whole p (n := 0) (by
      have zero := beq_iff_eq.mp h
      change (true && ((delta nt == 0) && true)) = true
      rw [zero];rfl)
    obtain ⟨a,_,rfl,k,next⟩ := Holes.stripWord p
    cases next with
    | @call _ _ part _ _ _ _ syn lic rest =>
      obtain ⟨b,_,rfl,l,r⟩ := Holes.stripWord rest
      cases r
      refine ⟨[],a,part ++ [b],by simp [Node.span],k,⟨by simpa [Node.span] using whole,?_⟩⟩
      rw [cons,add,cons,stamp,stamp,k,l,(summary lic syn).balance,beq_iff_eq.mp h]
      rfl
  · contradiction


private theorem braced {nested : NT → Bool}
    (p : Fits c env row xs) (h : closes nested row = true)
    (support : ∀ {nt env ts rest xs}, LexicalAudit.syntactic nt → Licensed c nt env ts rest xs →
      nested nt → Braced ts) : Braced (xs.flatMap Node.span) := by
  induction p with
  | done => contradiction
  | word t more ih =>
    rw [closes] at h
    case x_3 => simp
    rcases Bool.or_eq_true_iff.mp ((Bool.or_eq_true_iff.mp h).resolve_right (by simp)) with hit|tail
    · exact braces (.word _ more) hit
    · exact (ih tail).append _
  | token more ih =>
    rw [closes] at h
    case x_3 => simp
    rcases Bool.or_eq_true_iff.mp ((Bool.or_eq_true_iff.mp h).resolve_right (by simp)) with hit|tail
    · contradiction
    · exact (ih tail).append _
  | @call nt args _ _ _ rest _ syn lic more ih =>
    rcases Bool.or_eq_true_iff.mp h with left|right
    · rcases Bool.or_eq_true_iff.mp left with first|tail
      · contradiction
      · exact (ih tail).append _
    · cases rest with
      | nil =>
        cases more
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact support syn lic right
      | cons => contradiction

private def bodyAt (c : Config) (nt : NT) := (rows c nt).all (closes fun _ => false)
private def bodyOf (c : Config) (nt : NT) := (rows c nt).all (closes (bodyAt c))

theorem ended (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (yes : bodyOf c nt) : Braced ts := by
  obtain ⟨_,m,h⟩ := layout syn p
  rw [←p.span]
  apply braced h (List.all_eq_true.mp yes _ m)
  intro child env part rest ys syn lic ok
  obtain ⟨_,mem,b⟩ := layout syn lic
  rw [←lic.span]
  exact braced b (List.all_eq_true.mp ok _ mem) (by intros;contradiction)

private def baseKind (c : Config) (row : List Atom) :=
  isolated c 2 row ||
    match row with
    | [.call nt _] => nt == .TemplateLiteral || bodyOf c nt
    | _ => false

private theorem terminates (p : Licensed c .PrimaryExpression env ts rest xs) :
    Piece ts ∨ Braced ts := by
  have checked : (rows c .PrimaryExpression).all (baseKind c) = true := rfl
  obtain ⟨row,m,h⟩ := layout rfl p
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked _ m) with single|last
  · exact .inl ⟨by rw [←p.span];exact whole h single,(summary p rfl).balance⟩
  · split at last
    · cases h with
      | call s lic more =>
        cases more
        rw [←p.span]
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span]
        rcases Bool.or_eq_true_iff.mp last with template|body
        · cases beq_iff_eq.mp template
          exact .inl (Payload.template lic).toPiece
        · exact .inr (ended lic s body)
    · contradiction



private theorem base (p : Piece ts) {h : Head} (origin : subject ts = h)
    (start : ∀ t tail, ts = t :: tail → spellingOf t ≠ newWord ∧ spellingOf t ≠ optional) :
    Seed ts h := by
  refine ⟨origin,p.noEnd (fun t tail eq => (start t tail eq).2),
    fun t tail eq => (start t tail eq).1,?_⟩
  intro tail form pre eq body
  have same := p.tailEq body.toPiece (a := []) eq
  rw [same] at eq
  exact (List.append_cancel_right (show [] ++ tail = pre ++ tail from eq)).symm

theorem primary (p : Licensed c .PrimaryExpression env ts rest xs) : Seed ts .primary := by
  obtain ⟨t,tail,rfl,ok⟩ := leading p
  simp only [prefixWords,List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  obtain ⟨no,non,nos,noi⟩ := ok
  have origin : subject (t :: tail) = .primary := by simp [subject,nos,noi]
  rcases terminates p with single|ending
  · apply base single origin
    intro u us eq
    cases eq
    exact ⟨non,no⟩
  obtain ⟨pre,v,vs,end',word,piece⟩ := ending.parts
  refine ⟨origin,?_,?_,?_⟩
  · intro left a eq bad
    have one' := one a (by unfold spellingOf at bad;rw [stamp,bad];rfl)
    have same := piece.tailEq one' (end'.symm.trans eq)
    cases same
    rw [word] at bad
    contradiction
  · intro u us eq
    cases eq
    exact non
  · intro b f a eq body
    have same := piece.tailEq body.toPiece (end'.symm.trans eq)
    exact ((body.first _ _ same.symm).2.2 word).elim

theorem superSeed (e : spellingOf t = superWord) : Seed [t] .super := by
  apply base (one _ (by unfold spellingOf at e;rw [stamp,e];rfl)) (by simp [subject,e])
  intro u us eq
  cases eq
  rw [e]; decide

theorem importSeed (e : spellingOf t = importWord) : Seed [t] .importCall := by
  apply base (one _ (by unfold spellingOf at e;rw [stamp,e];rfl)) (by simp [subject,e];decide)
  intro u us eq
  cases eq
  rw [e];decide

theorem emptySeed : Seed [] .target :=
  ⟨rfl,by simp [NotOptional],by simp [NonNew],fun eq _ => (List.append_eq_nil_iff.mp eq.symm).1⟩

end Ecma262.Runtime.SourceAgreement.Localization.Chains
