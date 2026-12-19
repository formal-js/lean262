module

public import Ecma262.Grammar.Chart.Prefix.Total.Walk
public import Ecma262.Grammar.Chart.Prefix.Relation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix.Cover

/- This enumeration witnesses finiteness in the termination argument only.
The worklist starts at a single point, regardless of the size of the cover. -/

private def suffixes (xs : List α) : List (List α) :=
  (List.range (xs.length+1)).map fun n => xs.drop n

private theorem mem_suffixes {xs ys : List α} : ys ∈ suffixes xs ↔ ys <:+ xs := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.drop_suffix i xs
  · intro sub
    exact List.mem_map.mpr ⟨xs.length - ys.length,List.mem_range.mpr (by omega),
      (List.suffix_iff_eq_drop.mp sub).symm⟩

/-- The input point need not itself have arisen from a production.
In particular its atomic symbols can include arbitrarily nested options. -/
private def options : Atom → List Atom
  | .opt a => .opt a :: options a
  | a => [a]

private theorem self_mem (a : Atom) : a ∈ options a := by cases a <;> exact .head _

private theorem unwrap {a b : Atom} (mem : Atom.opt a ∈ options b) : a ∈ options b := by
  induction b with
  | opt b ih =>
    rw [options,List.mem_cons] at mem
    rcases mem with eq|mem
    · cases eq
      exact .tail _ (self_mem _)
    · exact .tail _ (ih mem)
  | _ => simp [options] at mem

private def fragments (xs : List Atom) :=
  suffixes xs ++ (xs.flatMap options).map fun a => [a]

private theorem fragment_iff {xs ys} :
    ys ∈ fragments xs ↔ ys <:+ xs ∨ ∃ a ∈ xs.flatMap options, [a] = ys := by
  simp only [fragments,List.mem_append,mem_suffixes,List.mem_map]

private theorem tail {xs a body} (mem : a::body ∈ fragments xs) : body ∈ fragments xs := by
  apply fragment_iff.mpr
  rcases fragment_iff.mp mem with sub|⟨_,_,eq⟩
  · exact .inl ((List.tail_suffix (a::body)).trans sub)
  · cases eq
    exact .inl (by simp)

private theorem head {xs a body} (mem : a::body ∈ fragments xs) : a ∈ xs.flatMap options := by
  rcases fragment_iff.mp mem with sub|⟨_,h,eq⟩
  · exact List.mem_flatMap.mpr ⟨a,sub.subset (.head _),self_mem a⟩
  · cases eq
    exact h

private theorem opt {xs a body} (mem : Atom.opt a :: body ∈ fragments xs) :
    [a] ∈ fragments xs := by
  obtain ⟨orig,inner,m⟩ := List.mem_flatMap.mp (head mem)
  exact fragment_iff.mpr (.inr ⟨a,List.mem_flatMap.mpr ⟨orig,inner,unwrap m⟩,rfl⟩)

private theorem restrict {xs a body} (mem : .noLT::a::body ∈ fragments xs) :
    [a] ∈ fragments xs := fragment_iff.mpr (.inr ⟨_,head (tail mem),rfl⟩)

private def nts := (List.range (NT.ClassControlLetter.ctorIdx + 1)).map NT.ofNat

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem allNT (nt : NT) : nt ∈ nts := by
  have inv : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  refine List.mem_map.mpr ⟨nt.ctorIdx,List.mem_range.mpr ?_,inv⟩
  cases nt <;> decide

private def origins (c : Config) (x : Point) : List (List Atom) :=
  x.body :: nts.flatMap (fun nt => (productions c nt).map Rule.rhs)

private def bodies (c : Config) (x : Point) := (origins c x).flatMap fragments

private theorem from_rule {r nt c} (x : Point) (rule : r ∈ productions c nt) :
    r.rhs ∈ bodies c x :=
  List.mem_flatMap.mpr ⟨r.rhs,.tail _ (List.mem_flatMap.mpr
    ⟨nt,allNT nt,List.mem_map.mpr ⟨r,rule,rfl⟩⟩),fragment_iff.mpr (.inl (by simp))⟩

private def assignments : List Param → List Env
  | [] => [fun _ => false]
  | p::ps => (assignments ps).flatMap fun ρ =>
      [(fun q => if q = p then false else ρ q), (fun q => if q = p then true else ρ q)]

private theorem assignment (ρ : Env) (ps : List Param) :
    ∃ π ∈ assignments ps, ∀ q ∈ ps, π q = ρ q := by
  induction ps with
  | nil => exact ⟨_,.head _,by simp⟩
  | cons p ps ih =>
    obtain ⟨π,mem,agree⟩ := ih
    refine ⟨fun q => if q = p then ρ p else π q, List.mem_flatMap.mpr ⟨π,mem,?_⟩,?_⟩
    · cases ρ p
      · exact .head _
      · exact .tail _ (.head _)
    · intro q h
      by_cases eq : q = p
      · subst q
        simp
      · simp [eq,agree q (List.mem_of_ne_of_mem eq h)]

private theorem allEnv (ρ : Env) : ρ ∈ assignments flags := by
  obtain ⟨π,mem,agree⟩ := assignment ρ flags
  have eq : π = ρ := funext fun q => agree q (listed q)
  exact eq ▸ mem

private def roles : List SemicolonRole := [.emptyStatement,.forSeparator,.doWhileEnd,.other]
private def gaps : List (Option Bool) := [none,some false,some true]

private def points (c : Config) (root : Point) : List Point :=
  (assignments flags).flatMap fun env =>
    roles.flatMap fun parent =>
      (bodies c root).flatMap fun body =>
        (suffixes root.before).flatMap fun before =>
          gaps.map fun gap => ⟨env,parent,body,before,gap⟩

private theorem points_iff (c : Config) (root x : Point) :
    x ∈ points c root ↔ x.body ∈ bodies c root ∧ x.before <:+ root.before := by
  cases x with
  | mk env parent body before gap =>
    simp only [points,List.mem_flatMap,List.mem_map,mem_suffixes,Point.mk.injEq]
    constructor
    · rintro ⟨_,_,_,_,_,hb,_,sub,_,_,rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨hb,sub⟩
    · rintro ⟨hb,sub⟩
      have p : parent ∈ roles := by cases parent <;> decide
      have g : gap ∈ gaps := by cases gap with
        | none => decide
        | some b => cases b <;> decide
      exact ⟨env,allEnv env,parent,p,body,hb,before,sub,gap,g,rfl,rfl,rfl,rfl,rfl⟩

private theorem suffix_of_append {xs ys zs : Stream} (sub : xs ++ ys <:+ zs) : ys <:+ zs :=
  (show ys <:+ xs ++ ys from ⟨xs,rfl⟩).trans sub

/-- Prior derivations shorten the remaining input by a prefix. Every
other transition preserves that input, and every new body comes from
a fragment of the initial body or of a production of this grammar. -/
theorem covered (c : Config) (t : Token) (rest : Stream) (root : Point) :
    Graph.Covered (Edge c t rest) root := by
  refine ⟨points c root, (points_iff ..).mpr ⟨List.mem_flatMap.mpr
    ⟨root.body,.head _,fragment_iff.mpr (.inl (by simp))⟩,by simp⟩,?_⟩
  intro x mem y edge
  obtain ⟨hb,sub⟩ := (points_iff ..).mp mem
  obtain ⟨src,origin,body⟩ := List.mem_flatMap.mp hb
  apply (points_iff ..).mpr
  cases edge with
  | prior _ => exact ⟨List.mem_flatMap.mpr ⟨src,origin,tail body⟩,suffix_of_append sub⟩
  | take => exact ⟨List.mem_flatMap.mpr ⟨src,origin,opt body⟩,sub⟩
  | restricted _ => exact ⟨List.mem_flatMap.mpr ⟨src,origin,restrict body⟩,sub⟩
  | call rule _ _ => exact ⟨from_rule root rule,sub⟩

end Ecma262.Grammar.Chart.Prefix.Cover
