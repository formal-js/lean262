module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Scan

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Categories Nesting Layouts Chains

def Name (t : Token) := binding (Operators.identify (spellingOf t)) = true

theorem name (p : Licensed c .BindingIdentifier env ts rest xs) :
    ∃ t, ts = [t] ∧ Name t := by
  obtain ⟨row,m,f⟩ := layout rfl p
  change _ ∈ [[Atom.call .Identifier []],[.word [121,105,101,108,100]],
    [.word [97,119,97,105,116]]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rw [←p.span]
  rcases m with rfl|rfl|rfl
  · cases f with
    | call _ lic more =>
      cases more
      obtain ⟨t,rfl,k⟩ := iden lic
      exact ⟨t,rfl,by rw [Name,k];rfl⟩
  all_goals
    obtain ⟨t,_,rfl,w,g⟩ := Holes.stripWord f
    cases g
    exact ⟨t,rfl,by rw [Name,spellingOf,w];rfl⟩

def opens : List Atom → Bool
  | .word [91] :: _ | .word [123] :: _ => true
  | _ => false

theorem first (h : Fits c env row xs) (ok : opens row) :
    ∃ t more, xs.flatMap Node.span = t :: more ∧
      (spellingOf t = [91] ∨ spellingOf t = [123]) := by
  unfold opens at ok
  split at ok
  · obtain ⟨t,_,rfl,w,_⟩ := Holes.stripWord h
    exact ⟨t,_,rfl,.inl w⟩
  · obtain ⟨t,_,rfl,w,_⟩ := Holes.stripWord h
    exact ⟨t,_,rfl,.inr w⟩
  · contradiction

theorem patternStart (p : Licensed c .BindingPattern env ts rest xs) :
    ∃ t more, ts = t :: more ∧ (spellingOf t = [91] ∨ spellingOf t = [123]) := by
  obtain ⟨row,m,f⟩ := layout rfl p
  change _ ∈ [[Atom.call .ObjectBindingPattern Holes.args],
    [.call .ArrayBindingPattern Holes.args]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rw [←p.span]
  rcases m with rfl|rfl <;> cases f with
  | call _ lic more =>
    cases more
    obtain ⟨_,mem,h⟩ := layout rfl lic
    have start := lic.span
    simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,←start]
    apply first h
    apply List.all_eq_true.mp _ _ mem
    rfl

def Start (pattern : Bool) (t : Token) :=
  Name t ∨ pattern = true ∧ (spellingOf t = [91] ∨ spellingOf t = [123])

theorem lexicalStart (p : Licensed c .LexicalBinding env ts rest xs) :
    ∃ t more, ts = t :: more ∧ Start (env .Pattern) t := by
  obtain ⟨r,m,en,_,d,rfl⟩ := p
  change _ ∈ rulesLexicalBinding at m
  simp only [rulesLexicalBinding,List.mem_cons,List.not_mem_nil,or_false] at m
  generalize eq : ts ++ rest = all at d
  rcases m with rfl|rfl
  · cases d with
    | call mem enabled sub ok more =>
      obtain ⟨t,rfl,h⟩ := name ⟨_,mem,enabled,ok,sub,rfl⟩
      cases ts with
      | nil =>
        have n := more.suffix
        simp at eq
        subst rest
        obtain ⟨_,bad⟩ := n
        have := congrArg List.length bad
        simp only [List.length_append,List.length_cons] at this
        omega
      | cons => have he := (List.cons.inj eq).1;cases he;exact ⟨_,_,rfl,.inl h⟩
  · cases d with
    | call mem enabled sub ok more =>
      obtain ⟨t,tail,rfl,h⟩ := patternStart ⟨_,mem,enabled,ok,sub,rfl⟩
      cases ts with
      | nil =>
        have n := more.suffix
        simp at eq
        subst rest
        obtain ⟨_,bad⟩ := n
        have := congrArg List.length bad
        simp only [List.length_append,List.length_cons] at this
        omega
      | cons => have he := (List.cons.inj eq).1;cases he;exact ⟨_,_,rfl,.inr ⟨en _ _ (.head _),h⟩⟩

theorem listStart (p : Licensed c .BindingList env ts rest xs) :
    ∃ t more, ts = t :: more ∧ Start (env .Pattern) t := by
  obtain ⟨row,m,f⟩ := layout rfl p
  let args := [Argument.pass .In,.pass .Yield,.pass .Await,.pass .Pattern]
  change _ ∈ [[Atom.call .LexicalBinding args],
    [.call .BindingList args,.word [44],.call .LexicalBinding args]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rw [←p.span]
  rcases m with rfl|rfl
  · cases f with
    | call _ lic more =>
      obtain ⟨t,_,rfl,h⟩ := lexicalStart lic
      exact ⟨_,_,rfl,h⟩
  · cases f with
    | call _ lic more =>
      obtain ⟨t,_,rfl,h⟩ := listStart lic
      exact ⟨_,_,rfl,h⟩
termination_by sizeOf xs
decreasing_by subst xs; simp [Node.production.sizeOf_spec];omega

structure Complete (w : Bool) (ts : Stream) : Prop where
  zero : depth ts = 0
  final : walk w 0 .need ts = .complete

theorem Complete.stop (p : Complete w ts) (b : Name t) (tail : Stream) :
    walk w 0 .need (ts ++ t :: tail) = .stuck := by
  rw [append,p.zero,p.final,Int.zero_add,walk,ite_eq_left rfl]
  have h : action w .complete (Operators.identify (spellingOf t)) = .stuck := by
    unfold Name at b
    simp [action,b]
  rw [h,stuck]

theorem Complete.unique (p : Complete w ts) (q : Complete w us)
    (a : Name t) (b : Name u) (eq : ts ++ t :: rest = us ++ u :: suffix) : ts = us := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,h⟩|⟨extra,rfl,h⟩
  · cases extra with
    | nil => rw [List.append_nil]
    | cons => cases h;exact Mode.noConfusion ((p.stop a _).symm.trans q.final)
  · cases extra with
    | nil => rw [List.append_nil]
    | cons => cases h;exact Mode.noConfusion ((q.stop b _).symm.trans p.final)

def headGoal := NT.CoverAwaitExpressionAndAwaitUsingDeclarationHead

theorem cover (p : Licensed c headGoal env ts rest xs) : Complete true ts :=
  ⟨(summary p rfl).balance,contract p (by decide) ⟨fun _ => rfl,by intro impossible;contradiction⟩ rfl⟩

def awaitRow : List Atom := [.call headGoal [.pass .Yield],
  .call .BindingList [.pass .In,.pass .Yield,.on .Await,.off .Pattern], .word [59]]

theorem awaitParts (p : Licensed c .AwaitUsingDeclaration env ts rest xs) :
    ∃ pre t mid last, ts = pre ++ t :: (mid ++ [last]) ∧ Complete true pre ∧ Name t ∧
      Fits c env awaitRow xs ∧ xs.map width = [pre.length,mid.length+1,1] := by
  obtain ⟨row,m,f⟩ := layout rfl p
  change _ ∈ [awaitRow] at m
  cases List.mem_singleton.mp m
  have g := f
  rw [←p.span]
  unfold awaitRow at f
  cases f with
  | call _ a tail =>
    cases tail with
    | call _ b last =>
      obtain ⟨t,mid,rfl,h⟩ := listStart b
      obtain ⟨semi,_,rfl,_,z⟩ := Holes.stripWord last
      cases z
      exact ⟨_,t,mid,semi,rfl,cover a,h.resolve_right (by rintro ⟨w,_⟩;contradiction),g,rfl⟩

theorem awaitStable : Statements.Stable .AwaitUsingDeclaration := by
  intro c env ts rest xs ys p q
  obtain ⟨pre,t,mid,last,rfl,h,a,f,x⟩ := awaitParts p
  obtain ⟨pre',u,mid',last',eq,k,b,g,y⟩ := awaitParts q
  cases h.unique k a b eq
  have rem := (List.cons.inj (List.append_cancel_left eq)).2
  have len := congrArg List.length rem
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at len
  exact ⟨f.tags.trans g.tags.symm,by rw [x,y,len]⟩

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
