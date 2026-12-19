module

public import Ecma262.Grammar.Notation.Terminals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Notation

/-- After optional expansion the only surviving children are the
terminals and nonterminals. Lookahead and no-LT assertions test a
position without creating a Parse Node. -/
def symbols : Atom → List Atom
  | .look _ _ | .noLT => []
  | .chars text => text.map fun n => .chars [n]
  | sym => [sym]

/-- One child per actual symbol. The production case checks the entire
subtree against the alternative list of the parameterized name. The
lexical derivation stored on a token covers that exact token. -/
inductive Children (c : Config) : List Atom → List Node → Prop
  | nil : Children c [] []
  | point (p : CodePoint) (next : Children c body ns) :
      Children c (.chars [p.val] :: body) (.terminal (input [p]) :: ns)
  | word (t : Token) (next : Children c body ns) :
      Children c (.word (t.text.map Fin.val) :: body) (.terminal [t] :: ns)
  | char (h : k.accepts p = true) (next : Children c body ns) :
      Children c (.char k :: body) (.terminal (input [p]) :: ns)
  | token (lex : Children c [.call nt args] below)
      (span : below.flatMap Node.span = input t.text) (next : Children c body ns) :
      Children c (.token nt args :: body) (.token nt t below :: ns)
  | production {nt : NT} {params : List Param} {rhs : List Atom} {chk : Condition}
      (row : (rhs,chk) ∈ alternatives c nt params)
      (children : Children c (rhs.flatMap symbols) below)
      (span : below.flatMap Node.span = part)
      (checked : chk.holds c (spelling part) = true) (next : Children c body ns) :
      Children c (.call nt (params.map .on) :: body)
        (.production nt part (fun p => params.contains p) below :: ns)

theorem Children.length_eq (h : Children c body ns) : body.length = ns.length := by
  induction h <;> simp [*]

private theorem prepend_points (ps : Source) (h : Children c body ns) :
    Children c ((symbols (.chars (ps.map Fin.val))) ++ body)
      (((input ps).map fun t => .terminal [t]) ++ ns) := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact .point p ih

private theorem cons_expand {a : Atom} {ρ : Env} {xs ys : List Atom} {body : List Atom}
    (h : xs ∈ choices ρ a) (k : ys ∈ expand ρ body) :
    xs ++ ys ∈ expand ρ (a :: body) :=
  List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,k,rfl⟩⟩

/-- Every compact derivation induces a tree of instances of the
explicit grammar. This includes all recursive calls and the lexical
subtrees on syntactic terminals, with the original spans and parameter
values at every node. -/
theorem children (d : Derivation c (productions c) ρ body ts rest) :
    ∃ rhs ∈ expand ρ body, Children c (rhs.flatMap symbols) (decode d.forest) := by
  induction d with
  | done => exact ⟨[],.head _,.nil⟩
  | @chars text env _ _ _ ps eq next ih =>
    subst text
    obtain ⟨rhs,mem,valid⟩ := ih
    refine ⟨_,cons_expand (xs := [.chars (ps.map Fin.val)]) (.head _) mem,?_⟩
    exact prepend_points ps valid
  | @word text env _ _ _ t eq next ih =>
    subst text
    obtain ⟨rhs,mem,valid⟩ := ih
    exact ⟨_,cons_expand (xs := [.word (t.text.map Fin.val)]) (.head _) mem,.word t valid⟩
  | @char env _ _ _ k p h next ih =>
    obtain ⟨rhs,mem,valid⟩ := ih
    exact ⟨_,cons_expand (xs := [.char k]) (.head _) mem,.char h valid⟩
  | noLT _ next ih =>
    obtain ⟨rhs,mem,valid⟩ := ih
    exact ⟨_,cons_expand (xs := [.noLT]) (.head _) mem,valid⟩
  | @look b _ _ _ _ opts _ next ih =>
    obtain ⟨rhs,mem,valid⟩ := ih
    exact ⟨_,cons_expand (xs := [.look b opts]) (.head _) mem,valid⟩
  | skip next ih =>
    obtain ⟨rhs,mem,valid⟩ := ih
    exact ⟨_,cons_expand (xs := []) (.head _) mem,valid⟩
  | take next ih =>
    obtain ⟨rhs,mem,valid⟩ := ih
    obtain ⟨head,h,k⟩ := List.mem_flatMap.mp mem
    exact ⟨_,List.mem_flatMap.mpr ⟨_,.tail _ h,k⟩,valid⟩
  | @token env nt args _ _ _ t sub next first second =>
    obtain ⟨head,h,lex⟩ := first
    change head ∈ [[.call nt ((suffix env args).map .on)]] at h
    cases List.mem_singleton.mp h
    obtain ⟨rhs,mem,valid⟩ := second
    refine ⟨_,cons_expand (xs := [.token nt ((suffix env args).map .on)]) (.head _) mem,?_⟩
    exact .token lex (by simpa [decode] using terminal_spans sub) valid
  | @call nt rule env args part ts _ _ row guard sub check next first second =>
    obtain ⟨head,h,tree⟩ := first
    obtain ⟨rhs,mem,valid⟩ := second
    refine ⟨_,cons_expand (xs := [.call nt ((suffix env args).map .on)]) (.head _) mem,?_⟩
    have eq : (fun p => (suffix env args).contains p) = bindArgs c env args := by
      funext p
      exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (suffix_iff ..))
    have row' : (head,rule.check) ∈ alternatives c nt (suffix env args) := by
      apply List.mem_flatMap.mpr
      refine ⟨rule,List.mem_filter.mpr ⟨row,(enabled_iff _).mpr guard⟩,?_⟩
      rw [eq]
      exact List.mem_map.mpr ⟨head,h,rfl⟩
    have full := Children.production row' tree (List.append_cancel_right (terminal_spans sub)) check valid
    rw [eq] at full
    exact full


/-- In particular a complete parse has exactly the expanded goal
symbol at its root, with its entire input span. -/
theorem goal_tree (d : Parse c nt args ts) :
    Children c [.call nt ((suffix (fun _ => false) args).map .on)] (decode [root d]) ∧
      (decode [root d]).flatMap Node.span = ts := by
  have same : d.forest = [root d] := by
    cases d with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  obtain ⟨rhs,mem,tree⟩ := children d
  change rhs ∈ [[.call nt ((suffix (fun _ => false) args).map .on)]] at mem
  cases List.mem_singleton.mp mem
  rw [←same]
  exact ⟨tree,by simpa using terminal_spans d⟩

end Ecma262.Grammar.Notation
