module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteIntact

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed Respell.Mixed.Context UnicodeRewrite NestedRewrite EscapedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {k : Context} {n : Nat} {ρ : Env} {args : List Argument}
    {ts us rest part : Grammar.Stream} {nt : NT} {r : Rule}
    {body : List Atom} {xs ys cs ds : List Node} {x y : Node}

def Rewritten (k : Context) (n : Nat) (ρ : Env) (body : List Atom)
    (xs : List Node) (suffix : Grammar.Stream) :=
  ∃ out ys, Moves .outside (xs.flatMap Node.span) out .outside ∧
    DerivesAt k n ρ body (out ++ suffix) suffix ys ∧ Row body xs ys

theorem Rewritten.done : Rewritten k n ρ [] [] ts := ⟨[],[],.nil _,⟨.done,trivial,rfl⟩,.nil⟩

/-- The fragment includes the actual token following the rewritten
point so newly emitted Unicode escapes are checked against that suffix. -/
private theorem ordinary_atom (u : k.unicode = true)
    (d : Chart.D (cfgN k n) (bindArgs (cfgN k n) k.env pass) [.call .PatternCharacter []]
      (part ++ ts) ts)
    (plan : Moves .outside (xs.flatMap Node.span) us .outside)
    (parsed : DerivesAt k n k.env body (us ++ rest) rest ys) (row : Row body xs ys) :
    Rewritten k n k.env (.call .Atom pass :: body)
      (.production .Atom part (bindArgs (cfgN k n) k.env pass) d.forest :: xs) rest := by
  obtain ⟨p,rfl,eq,plain⟩ := original d
  obtain ⟨children,read,edit⟩ := literal u plain
  obtain ⟨a,o,f⟩ := read (.done (ts := us ++ rest)) trivial
  obtain ⟨b,order,g⟩ := Count.ordered_shift k.main n a o
  rw [eq,show bindArgs (cfgN k n) k.env pass = k.env from k.same]
  refine ⟨_,_,(Moves.outer (Plan.point plain)).join plan,?_,.call edit row⟩
  rw [List.append_assoc]
  exact prepend ⟨b,ordered_recursively _ order,g.trans f⟩ parsed

private theorem retained (known : UnicodeDisplay.role nt ≠ .unknown)
    (d : Chart.D (cfgN k n) ρ [.call nt args] (part ++ ts) ts)
    (ord : recursivelyOrdered d)
    (tree : d.forest = [.production nt part (bindArgs (cfgN k n) ρ args) cs])
    (valid : UnicodeDisplay.Valid .outside (spelling part) .outside)
    (unchanged : active nt = true →
      Edit (.production nt part (bindArgs (cfgN k n) ρ args) cs)
        (.production nt part (bindArgs (cfgN k n) ρ args) cs))
    (delta : Delta ts (us ++ rest)) (plan : Moves .outside (xs.flatMap Node.span) us .outside)
    (parsed : DerivesAt k n ρ body (us ++ rest) rest ys) (row : Row body xs ys) :
    Rewritten k n ρ (.call nt args :: body)
      (.production nt part (bindArgs (cfgN k n) ρ args) cs :: xs) rest := by
  obtain ⟨sub,o,f⟩ := replay_part (c := cfgN k n) k.main d ord
    (by simp [safeAtom,known]) delta
  refine ⟨_,_,(Moves.keep valid).join plan,?_,.call (t := part) (ds := cs) ?_ row⟩
  · rw [List.append_assoc]
    exact prepend ⟨sub,o,f.trans tree⟩ parsed
  split
  · exact unchanged ‹_›
  · exact ⟨rfl,rfl⟩

private theorem descend (a : active nt = true) (mem : r ∈ productions (cfgN k n) nt)
    (on : ∀ p b, (p,b) ∈ r.conditions → bindArgs (cfgN k n) ρ args p = b)
    (reg : r.rhs.all regular = true) (guard : r.check = .always)
    (span : cs.flatMap Node.span = part)
    (sub : Rewritten k n (bindArgs (cfgN k n) ρ args) r.rhs cs (us ++ rest))
    (plan : Moves .outside (xs.flatMap Node.span) us .outside)
    (parsed : DerivesAt k n ρ body (us ++ rest) rest ys) (row : Row body xs ys) :
    Rewritten k n ρ (.call nt args :: body)
      (.production nt part (bindArgs (cfgN k n) ρ args) cs :: xs) rest := by
  obtain ⟨t,to',tf⟩ := parsed
  obtain ⟨front,ds,first,⟨d,o,f⟩,children⟩ := sub
  have unranked : nt ≠ .RegExpUnicodeEscapeSequence := by intro eq;subst nt;contradiction
  rw [span] at first
  refine ⟨_,_,first.join plan,?_,.call (t := front) (ds := ds) ?_ row⟩
  · rw [List.append_assoc]
    refine ⟨.call (part := front) (ts := us ++ rest) mem on d (by rw [guard];rfl) t,?_,?_⟩
    · simp only [recursivelyOrdered,Priority.obeys]
      exact ⟨by simp [orderedChoice,cfgN,config,k.main,unranked],o,to'⟩
    · rw [Derivation.forest,tf,f]
  · rw [ite_eq_left a]
    exact Row.edit a (main_rule (c := cfgN k n) k.main a mem) reg children


/-- Work from the right to the left so that the exact residual input
for every negative lookahead and priority test is available. -/
theorem translate (u : k.unicode = true) (d : Chart.D (cfgN k n) ρ body ts rest)
    (env : ρ = k.env) (ok : body.all nested = true) (law : recursivelyOrdered d)
    (delta : Delta rest us) :
    Rewritten k n ρ body d.forest us := by
  induction d generalizing us with
  | done => exact .done
  | @chars txt _ _ tail _ ps h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨pa,pb⟩ := Bool.and_eq_true_iff.mp ok.1
    have first : UnicodeDisplay.Valid .outside (spelling (input ps)) .outside := by
      rw [Notation.spelling_input,h];exact ⟨pa,eq_of_beq pb⟩
    obtain ⟨out,ys,plan,⟨t,o,f⟩,row⟩ := ih env ok.2 law delta
    refine ⟨_,_,plan.prefix first,?_,.chars row⟩
    rw [List.append_assoc]
    exact ⟨.chars h t,o,congrArg (List.cons _) f⟩
  | skip _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨out,ys,p,⟨t,o,f⟩,row⟩ := ih env ok.2 law delta
    exact ⟨_,_,p,⟨.skip t,o,f⟩,.skip row⟩
  | take _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨out,ys,p,⟨t,o,f⟩,row⟩ := ih env
      (by rw [List.all_cons,Bool.and_eq_true];exact ⟨optional ok.1,ok.2⟩) law delta
    exact ⟨_,_,p,⟨.take t,o,f⟩,.take row⟩
  | @call nt rule ρ args part tail _ _ mem on sub check next left right =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨prior,inside,later⟩ := law
    obtain ⟨out,ys,plan,after,row⟩ := right env ok.2 later delta
    have step := plan.delta delta
    rw [next.forest_span] at step
    have called : ∃ e : Chart.D (cfgN k n) ρ [.call nt args] (part ++ tail) tail,
        recursivelyOrdered e ∧
        e.forest = [.production nt part (bindArgs (cfgN k n) ρ args) sub.forest] :=
      ⟨.call (part := part) (ts := tail) mem on sub check .done,⟨prior,inside,trivial⟩,rfl⟩
    obtain ⟨first,o,f⟩ := called
    rw [Derivation.forest]
    by_cases activeHead : active nt = true
    · have head := Ecma262.RegExp.Reader.EscapedRewrite.pass_args ok.1 activeHead
      subst args ρ
      rcases unfoldRule activeHead (main_rule (c := cfgN k n) k.main activeHead mem) with
        ⟨rfl,h⟩|⟨rfl,h|h⟩|⟨reg,can,guard⟩
      · generalize rule.rhs = rhs at sub h
        subst rhs
        exact ordinary_atom u sub plan after row
      · generalize rule.rhs = rhs at sub h
        subst rhs
        obtain ⟨edit,yes⟩ := escape (c := cfgN k n) k.main (head_mode k u n) sub
        exact retained (by decide) first o f yes (fun _ => edit) step plan after row
      · have substitute : ∃ front ds, Moves .outside part front .outside ∧
            DerivesAt k n (bindArgs (cfgN k n) k.env pass) rule.rhs (front ++ (out ++ us)) (out ++ us) ds ∧
            Edit (.production .Atom part (bindArgs (cfgN k n) k.env pass) sub.forest)
              (.production .Atom front (bindArgs (cfgN k n) k.env pass) ds) := by
          generalize rule.rhs = rhs at sub h ⊢
          subst rhs
          exact character u sub inside step
        obtain ⟨front,ds,across,⟨d,ord,f⟩,edit⟩ := substitute
        have guard : rule.check = .always := by
          change _ ∈ rulesAtom at mem
          simp only [rulesAtom,List.mem_cons,List.not_mem_nil,or_false] at mem
          repeat' (first | (rcases mem with rfl | mem) | cases mem)
          all_goals rfl
        obtain ⟨t,to',tf⟩ := after
        refine ⟨_,_,across.join plan,?_,.call (t := front) (ds := ds) edit row⟩
        rw [List.append_assoc]
        refine ⟨.call (part := front) (ts := out ++ us) mem on d (by rw [guard];rfl) t,?_,?_⟩
        · simp only [recursivelyOrdered,Priority.obeys]
          exact ⟨by simp [orderedChoice,cfgN,config,k.main],ord,to'⟩
        · rw [Derivation.forest,tf,f]
      · have built := left k.same can inside step
        exact descend activeHead mem on reg guard (List.append_cancel_right sub.forest_span)
          built plan after row
    have isMeta : metadata nt = true := by
      have read : (if active nt then passes args else metadata nt) = true := ok.1
      rwa [ite_eq_right activeHead] at read
    have known : UnicodeDisplay.role nt ≠ .unknown := by
      unfold metadata at isMeta; split at isMeta <;> first | contradiction | decide
    exact retained known first o f (metadata_valid (c := cfgN k n) k.main isMeta first)
      (fun bad => (activeHead bad).elim) step plan after row
  | _ => rw [List.all_cons,Bool.and_eq_true] at ok; have bad := ok.1;contradiction


theorem root_form (u : k.unicode = true)
    (d : Chart.D (cfgN k n) baseEnv [.call .Pattern k.flags] ts rest)
    (ord : recursivelyOrdered d) :
    Rewritten k n baseEnv [.call .Pattern k.flags] d.forest rest := by
  cases d with
  | call mem on sub _ next =>
    cases next
    change _ ∈ rulesPattern at mem
    cases List.mem_singleton.mp mem
    have moved := translate u sub rfl rfl ord.2.1 (.same _)
    exact descend (nt := .Pattern) (us := []) rfl mem on rfl rfl (List.append_cancel_right sub.forest_span)
      moved (Moves.nil _) ⟨.done,trivial,rfl⟩ .nil

theorem reparse {src : Source} (u : k.unicode = true)
    (yes : accepted k.annex k.unicode k.sets true src x) :
    ∃ dest y, Moves .outside (input src) (input dest) .outside ∧
      accepted k.annex k.unicode k.sets true dest y ∧ Edit x y := by
  obtain ⟨n,d,o,rfl,count,valid⟩ := yes
  obtain ⟨out,ms,plan,read,row⟩ := root_form u d o
  have top := d.forest_span
  rw [List.append_nil] at top read
  rw [top] at plan
  obtain ⟨e,order,f⟩ := read
  have written := canonical (c := cfgN k n) k.main e rfl
  have coverage := e.forest_span
  rw [List.append_nil] at coverage
  rw [coverage] at written
  rw [← written] at plan
  have eq : ms = [root e] := f.symm.trans (root_forest e)
  rw [root_forest,eq] at row
  obtain ⟨edit,ready⟩ := Ecma262.RegExp.Reader.NestedRewrite.root_edit row valid
  refine ⟨_,_,plan,?_,edit⟩
  refine ⟨n,?_⟩
  rw [written]
  exact ⟨e,order,rfl,count.trans edit.count,ready⟩

end Ecma262.RegExp.Reader.ClassRewrite
