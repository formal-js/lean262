module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteRules

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed Respell.Mixed.Context UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Context} {n : Nat} {ρ : Env} {args : List Argument}
    {ts rest part : Grammar.Stream} {nt : NT} {r : Rule}
    {body : List Atom} {xs ys cs : List Node} {x y : Node}

private theorem prepend (a : DerivesAt k n k.env [.call .Atom pass] ts part [x])
    (b : DerivesAt k n k.env body part rest ys) :
    DerivesAt k n k.env (.call .Atom pass :: body) ts rest (x :: ys) := by
  obtain ⟨d,p,f⟩ := a
  obtain ⟨e,q,g⟩ := b
  cases d with
  | call mem on sub check next =>
    cases next
    simp only [Derivation.forest,List.cons.injEq] at f
    refine ⟨.call mem on sub check e,⟨p.1,p.2.1,q⟩,?_⟩
    rw [Derivation.forest,g,f.1]

def Mapped (k : Context) (n : Nat) (ρ : Env) (body : List Atom)
    (ts rest : Grammar.Stream) (xs : List Node) :=
  ∃ ys, DerivesAt k n ρ body (write ts) (write rest) ys ∧ Row body xs ys

private theorem leaf (u : k.unicode = true)
    (d : Chart.D (cfgN k n) (bindArgs (cfgN k n) k.env pass) [.call .PatternCharacter []]
      (part ++ ts) ts)
    (tail : Mapped k n k.env body ts rest xs) :
    Mapped k n k.env (.call .Atom pass :: body) (part ++ ts) rest
      (.production .Atom part (bindArgs (cfgN k n) k.env pass) d.forest :: xs) := by
  obtain ⟨p,rfl,eq,plain⟩ := original d
  obtain ⟨children,read,edit⟩ := literal u plain
  obtain ⟨a,o,f⟩ := read (.done (ts := write ts)) trivial
  obtain ⟨b,order,g⟩ := Count.ordered_shift k.main n a o
  obtain ⟨ys,t,row⟩ := tail
  unfold Mapped
  rw [eq,write_append,write_input,List.flatMap_singleton,
    show bindArgs (cfgN k n) k.env pass = k.env from k.same]
  exact ⟨_,prepend ⟨b,ordered_recursively _ order,g.trans f⟩ t,.call edit row⟩

private theorem fixed (mem : r ∈ productions (cfgN k n) nt)
    (on : ∀ p b, (p,b) ∈ r.conditions → bindArgs (cfgN k n) ρ args p = b)
    (d : Chart.D (cfgN k n) (bindArgs (cfgN k n) ρ args) r.rhs (part ++ ts) ts)
    (guard : r.check.holds (cfgN k n) (spelling part))
    (free : Free (part ++ ts)) (op : opaqueNT nt = true)
    (off : active nt = false) (tail : Mapped k n ρ body ts rest xs) :
    Mapped k n ρ (.call nt args :: body) (part ++ ts) rest
      (.production nt part (bindArgs (cfgN k n) ρ args) d.forest :: xs) := by
  have result := rerun (c := cfgN k n) k.main d free (group_rules op mem (unblocked d free))
  have same : write part = part := by
    obtain ⟨_,_,eq⟩ := result; exact stable_part d eq
  have unranked : nt ≠ .RegExpUnicodeEscapeSequence := by intro eq;subst nt;contradiction
  obtain ⟨ys,⟨t,to',tf⟩,row⟩ := tail
  unfold Mapped
  rw [write_append,same] at result ⊢
  obtain ⟨a,ao,af⟩ := result
  refine ⟨_,⟨.call (part := part) (ts := write ts) mem on a guard t,?_,?_⟩,
    .call (s := part) (t := part) (ds := d.forest) ?_ row⟩
  · simp only [recursivelyOrdered,Priority.obeys]
    exact ⟨by simp [orderedChoice,cfgN,config,k.main,unranked],ao,to'⟩
  · rw [Derivation.forest,tf,af]
  · rw [off];exact ⟨rfl,rfl⟩

private theorem structural (a : active nt = true) (mem : r ∈ productions (cfgN k n) nt)
    (on : ∀ p b, (p,b) ∈ r.conditions → bindArgs (cfgN k n) ρ args p = b)
    (reg : r.rhs.all regular = true) (guard : r.check = .always)
    (sub : Mapped k n (bindArgs (cfgN k n) ρ args) r.rhs (part ++ ts) ts cs)
    (tail : Mapped k n ρ body ts rest xs) :
    Mapped k n ρ (.call nt args :: body) (part ++ ts) rest
      (.production nt part (bindArgs (cfgN k n) ρ args) cs :: xs) := by
  obtain ⟨ys,⟨t,to',tf⟩,row⟩ := tail
  obtain ⟨ds,read,children⟩ := sub
  have unranked : nt ≠ .RegExpUnicodeEscapeSequence := by intro eq;subst nt;contradiction
  unfold Mapped
  rw [write_append] at read ⊢
  obtain ⟨d,o,f⟩ := read
  refine ⟨_,⟨.call (part := write part) (ts := write ts) mem on d (by rw [guard];rfl) t,?_,?_⟩,
    .call (t := write part) (ds := ds) ?_ row⟩
  · simp only [recursivelyOrdered,Priority.obeys]
    exact ⟨by simp [orderedChoice,cfgN,config,k.main,unranked],o,to'⟩
  · rw [Derivation.forest,tf,f]
  · rw [ite_eq_left a]
    exact Row.edit a (main_rule (c := cfgN k n) k.main a mem) reg children


/-- Rebuild all matched spans and trees for an arbitrary continuation.
Each generated rule is covered. In particular the supplied suffix
participates in the check of newly inserted Unicode escapes. -/
theorem translate (u : k.unicode = true) (d : Chart.D (cfgN k n) ρ body ts rest)
    (env : ρ = k.env) (free : Free ts) (ok : body.all supported = true) :
    Mapped k n ρ body ts rest d.forest := by
  induction d with
  | done => exact ⟨[],⟨.done,trivial,rfl⟩,.nil⟩
  | @chars _ _ _ tail _ ps h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨ys,⟨t,o,f⟩,row⟩ := ih env free.tail ok.2
    unfold Mapped
    rw [write_append,stable_text ok.1 h]
    exact ⟨_,⟨.chars h t,o,by rw [Derivation.forest,f]⟩,.chars row⟩
  | skip _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨ys,⟨t,o,f⟩,row⟩ := ih env free ok.2
    exact ⟨_,⟨.skip t,o,f⟩,.skip row⟩
  | take _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨ys,⟨t,o,f⟩,row⟩ := ih env free (by rw [List.all_cons,Bool.and_eq_true];exact ⟨option _ ok.1,ok.2⟩)
    exact ⟨_,⟨.take t,o,f⟩,.take row⟩
  | @call nt rule ρ args part tail _ _ mem on sub check next left right =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have after := right env free.tail ok.2
    by_cases activeHead : active nt = true
    · have head := forwards ok.1 activeHead
      subst args ρ
      rcases inspect activeHead (main_rule (c := cfgN k n) k.main activeHead mem) sub free with
        ⟨rfl,h⟩|⟨reg,can,guard⟩
      · rw [Derivation.forest]
        generalize rule.rhs = rhs at sub h
        subst rhs
        exact leaf u sub after
      exact structural activeHead mem on reg guard (left k.same free can) after
    have off := Bool.eq_false_iff.mpr activeHead
    have opaqueHead : opaqueNT nt = true := by
      have read : (if active nt then passes args else opaqueNT nt) = true := ok.1
      rwa [ite_eq_right activeHead] at read
    exact fixed mem on sub check free opaqueHead off after
  | _ => rw [List.all_cons,Bool.and_eq_true] at ok; have bad := ok.1;contradiction


private theorem goal (u : k.unicode = true)
    (d : Chart.D (cfgN k n) baseEnv [.call .Pattern k.flags] ts rest) (free : Free ts) :
    Mapped k n baseEnv [.call .Pattern k.flags] ts rest d.forest := by
  cases d with
  | call mem on sub _ next =>
    cases next
    change _ ∈ rulesPattern at mem
    cases List.mem_singleton.mp mem
    exact structural (nt := .Pattern) rfl mem on rfl rfl (translate u sub rfl free rfl)
      ⟨[],⟨.done,trivial,rfl⟩,.nil⟩

theorem root_edit (row : Row [.call .Pattern k.flags] [x] [y])
    (ok : validPattern k.annex x = true) : Edit x y ∧ validPattern k.annex y = true := by
  cases row with
  | @call _ _ _ _ e _ _ _ _ _ h =>
    have rel : Edit _ _ := h
    exact ⟨rel,rel.valid ⟨k.annex,true,e .UnicodeSetsMode,by simp⟩ rfl ok⟩

/-- All Unicode-mode parses on this domain admit the simultaneous
substitution, at the same total capture count. No determinacy premise
or chosen bound on the depth of the syntax tree is needed. -/
theorem accepted_write {source : Source}
    (u : k.unicode = true) (free : Free (input source))
    (yes : accepted k.annex k.unicode k.sets true source x) :
    ∃ y, accepted k.annex k.unicode k.sets true (source.flatMap chunk) y ∧ Edit x y := by
  obtain ⟨n,d,_,rfl,count,valid⟩ := yes
  have rebuilt := goal (n := n) u d free
  unfold Mapped at rebuilt
  rw [root_forest,write_input] at rebuilt
  obtain ⟨ys,⟨e,o,f⟩,row⟩ := rebuilt
  have eq : ys = [root e] := f.symm.trans (root_forest e)
  rw [eq] at row
  obtain ⟨edit,ready⟩ := root_edit row valid
  exact ⟨root e,⟨n,e,o,rfl,count.trans edit.count,ready⟩,edit⟩

theorem Edit.aligned {slots : Slots} (h : Edit slots.pattern y)
    (full : (Respell.shape slots.annexB slots.pattern).isSome = true) : Aligned slots y :=
  .inr (.inr ⟨h.count,h.names,.inl ⟨full,h.shape _ _ _ [] h.toFamily (.here _) (.here _)⟩⟩)

end Ecma262.RegExp.Reader.NestedRewrite
