module

public import Ecma262.Runtime.MemoryStability.Records
public import Ecma262.Runtime.MemoryStability.Order

@[expose] public section

/-!
Consequences of the normative execution rules relevant to the shared
memory guidelines (draft § Shared Memory Guidelines). The swap theorem
concerns candidate event graphs. Changing the program before events
are generated additionally needs a correspondence between the programs'
operational runs. No transformation principle is added as a validity rule.
-/

namespace Ecma262.Runtime.MemoryStability.Adjacent
open Memory

variable {E : Type} [DecidableEq E] {x : Execution E} {a b u v : E} {mo mo' : Rel E}
  {p : Adjacent x a b}

theorem Extension.write_sc (ext : p.Extension mo mo') (w : (x.event u).writes)
    (sc : (x.event v).sc) (h : mo' u v) : mo u v := by
  rcases ext.moved _ _ h with old|⟨rfl,r⟩|⟨rfl,m⟩
  · exact old
  · exact False.elim (r.only.2 w)
  · exact False.elim (m.2.1 sc)

theorem Extension.sc_read (ext : p.Extension mo mo') (sc : (x.event u).sc)
    (r : (x.event v).reads) (h : mo' u v) : mo u v := by
  rcases ext.moved _ _ h with old|⟨rfl,m⟩|⟨rfl,w⟩
  · exact old
  · exact False.elim (m.2 sc)
  · exact False.elim (w.only.2 r)

theorem Extension.sequential (ext : p.Extension mo mo') (ok : x.Valid)
    (order : x.memoryOrder mo) : p.result.memoryOrder mo' := by
  refine ⟨ext.total,fun _ _ h => ext.extendsHB h,?_,?_⟩
  · intro i w fromWrite
    obtain ⟨r,reg⟩ := Option.isSome_iff_exists.mp
      (show (x.event i).region.isSome = true from by
        have reads : (x.event i).reads := fromWrite.1
        cases e : x.event i <;> simp_all [Event.reads,Event.region])
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp fromWrite.2.1
    have write := ((ok.sourcesOk i r fromWrite.1 reg).2.2 j w hit).1
    rintro ⟨v,wv,sc,wFirst,last,alternative⟩
    refine order.2.2.1 i w fromWrite ⟨v,wv,sc,ext.write_sc write sc wFirst,
      ext.sc_read sc fromWrite.1 last,?_⟩
    rcases alternative with sync|⟨wi,vi,sw,same⟩|⟨wi,wv',si,same⟩
    · exact .inl sync
    · exact .inr (.inl ⟨ext.write_read ok write fromWrite.1 wi,
        ext.write_read ok wv fromWrite.1 vi,sw,same⟩)
    · have before : x.hb w v := by
        rcases ext.recover ok wv' with before|⟨_,eq⟩
        · exact before
        · subst v; exact False.elim (p.left.2.1 sc)
      exact .inr (.inr ⟨ext.write_read ok write fromWrite.1 wi,before,si,same⟩)
  · intro w write sc
    obtain ⟨prior,finite⟩ := order.2.2.2 w write sc
    refine ⟨b :: prior,fun i ri same before => ?_⟩
    rcases ext.moved _ _ before with old|⟨eq,_⟩|⟨eq,later⟩
    · exact List.mem_cons_of_mem _ (finite _ ri same old)
    · exact List.mem_cons.mpr (.inl eq)
    · subst w
      exact False.elim (later.2.1 sc)

theorem Extension.host (ext : p.Extension mo mo') (ok : x.Valid) : p.result.validHost := by
  refine ⟨ok.hostOk.1,ok.hostOk.2.1,fun i h => ext.acyclic (u := i) (v := i) ?_ rfl⟩
  suffices all : ∀ u v, Path (fun j k => p.result.hostSync j k ∨ p.result.agentOrder j k) u v →
      p.result.hb u v from all i i h
  intro u v path
  induction path with
  | edge e =>
    rcases e with host|agent
    · exact .edge (.inr (.inl (.inr (.inr host))))
    · exact .edge (.inl agent)
  | trans _ _ l r => exact .trans l r

variable (p : Adjacent x a b)

theorem compose {i ws bs} (h : x.Compose i ws bs) : p.result.Compose i ws bs := by
  induction h with
  | nil => exact .nil
  | write ev atByte _ ih => exact .write ev atByte ih
  | rmw ev _ atByte _ l r => exact .rmw ev l atByte r

theorem values {e : E} {bs : Bytes} : p.result.valueOfRead e bs ↔ x.valueOfRead e bs := by
  constructor
  · rintro ⟨r,s,rs,h⟩
    refine ⟨r,s,rs,?_⟩
    suffices aux : ∀ i ws out, p.result.Compose i ws out → x.Compose i ws out from aux _ _ _ h
    intro i ws out ok
    induction ok with
    | nil => exact .nil
    | write ev atByte _ ih => exact .write ev atByte ih
    | rmw ev _ atByte _ l r => exact .rmw ev l atByte r
  · rintro ⟨r,s,rs,h⟩
    exact ⟨r,s,rs,p.compose h⟩

/-- Swapping adjacent unordered reads or disjoint unordered writes
under the stated initialization hypothesis preserves validity, with
exactly the same observations for every event occurrence. -/
theorem valid (ok : x.Valid) : p.result.Valid := by
  obtain ⟨mo,order⟩ := ok.sequential
  obtain ⟨mo',ext⟩ := p.extension ok order
  exact ⟨ok.sourcesOk,ext.host ok,⟨fun _ h => ext.acyclic h rfl,fun _ _ _ => Path.trans⟩,
    fun i r => p.values.mpr (ok.chosenOk i r),ext.coherent ok,ok.tear,
    mo',ext.sequential ok order⟩

end Ecma262.Runtime.MemoryStability.Adjacent
