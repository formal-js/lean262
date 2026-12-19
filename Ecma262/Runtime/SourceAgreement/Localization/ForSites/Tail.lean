module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Guard

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Layouts Nesting

def view (xs : List Node) := xs.map fun x => (tag x,width x)
abbrev View := List (Tag × Nat)
def word : Tag × Nat := (.word,1)
def part (c : Config) (env : Env) (nt : NT) (args : List Argument) (ts : Stream) : Tag × Nat :=
  (.call nt (bindArgs c env args),ts.length)

theorem same (e : view xs = view ys) : xs.map tag = ys.map tag ∧ xs.map width = ys.map width := by
  exact ⟨by simpa [view,Function.comp_def] using congrArg (List.map Prod.fst) e,
    by simpa [view,Function.comp_def] using congrArg (List.map Prod.snd) e⟩

def withIn := [Argument.on .In,.pass .Yield,.pass .Await]
def noIn := [Argument.off .In,.pass .Yield,.pass .Await]
def optional (c : Config) (env : Env) (args : List Argument) (ts : Stream) : View :=
  if ts.isEmpty then [] else [part c env .Expression args ts]

theorem present (p : Licensed c .Expression (bindArgs c env args) ts rest xs) :
    optional c env args ts = [part c env .Expression args ts] := by
  cases ts
  · have k := nullable p; contradiction
  · rfl

structure Balanced (ts : Stream) : Prop where
  positive : Enclosure.Nonnegative ts
  zero : depth ts = 0

def Close (t : Token) := t.text.map Fin.val = [41]

theorem Balanced.excludes (p : Balanced ts) (q : Balanced us)
    (eq : us = ts ++ t :: suffix) (b : Close t) : False := by
  have pos := q.positive (ts ++ [t])
  have neg : depth (ts ++ [t]) < 0 := by
    unfold Close at b
    rw [add,p.zero,cons,stamp,b]
    decide
  cases suffix with
  | nil => rw [←eq,q.zero] at neg;contradiction
  | cons => exact Int.not_le.mpr neg (pos _ _ (by rw [List.append_assoc];exact eq))

theorem Balanced.split (p : Balanced ts) (q : Balanced us)
    (b : Close t) (a : Close u) (eq : ts ++ t :: rest = us ++ u :: suffix) :
    ts = us ∧ rest = suffix := by
  have same : ts = us := by
    rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,h⟩|⟨extra,rfl,h⟩
    · cases extra with
      | nil => rw [List.append_nil]
      | cons => cases h;exact (p.excludes q rfl b).elim
    · cases extra with
      | nil => rw [List.append_nil]
      | cons => cases h;exact (q.excludes p rfl a).elim
  cases same
  exact ⟨rfl,(List.cons.inj (List.append_cancel_left eq)).2⟩

def suffix (c : Config) (env : Env) (body : Stream) :=
  [word,part c env .Statement Statements.yAr body]

def finish := [Atom.word [41],stmt]

abbrev Der (c : Config) := Derivation c (productions c)

theorem closing (d : Der c env finish ts rest) :
    ∃ t body, ts = t :: (body ++ rest) ∧ Close t ∧ view d.forest = suffix c env body := by
  unfold finish stmt at d
  cases d with
  | word h more =>
    cases more with
    | call _ _ _ _ last =>
      cases last
      exact ⟨_,_,rfl,h,rfl⟩

def finishOpt := Atom.opt Statements.expr :: finish

def End (c : Config) (env : Env) (ts rest : Stream) (v : View) :=
  ∃ pre t body, ts = pre ++ t :: (body ++ rest) ∧ Balanced pre ∧ Close t ∧
    v = optional c env withIn pre ++ suffix c env body

theorem endOpt (d : Der c env finishOpt ts rest) : End c env ts rest (view d.forest) := by
  unfold finishOpt Statements.expr at d
  cases d with
  | skip more =>
    obtain ⟨t,body,eq,h,v⟩ := closing more
    exact ⟨[],t,body,eq,⟨by intro a u b e;simp at e,rfl⟩,h,v⟩
  | take more =>
    cases more with
    | call m en sub check tail =>
      have lic : Licensed _ .Expression _ _ _ _ := ⟨_,m,en,check,sub,rfl⟩
      obtain ⟨t,body,eq,h,v⟩ := closing tail
      refine ⟨_,t,body,by rw [eq],⟨Enclosure.nonnegative rfl lic,(summary lic rfl).balance⟩,h,?_⟩
      rw [present (args := withIn) lic,←v];rfl

theorem End.unique (p : End c env ts rest x) (q : End c env ts rest y) : x = y := by
  obtain ⟨_,_,_,rfl,b,h,rfl⟩ := p
  obtain ⟨_,_,_,eq,a,k,rfl⟩ := q
  obtain ⟨rfl,e⟩ := b.split a h k eq
  cases List.append_cancel_right e
  rfl

def Maybe (c : Config) (env : Env) (args : List Argument) (ts : Stream) :=
  ts = [] ∨ ∃ rest xs, Licensed c .Expression (bindArgs c env args) ts rest xs

def semiOpt (args : List Argument) (tail : List Atom) :=
  Atom.opt (.call .Expression args) :: .word [59] :: tail

theorem throughSemi (d : Der c env (semiOpt args tail) ts rest) :
    ∃ pre t more, ts = (pre ++ [t]) ++ more ∧ t.text.map Fin.val = [59] ∧
      Statements.Semi (pre ++ [t]) ∧ Maybe c env args pre ∧
      ∃ e : Der c env tail more rest,
        view d.forest = optional c env args pre ++ word :: view e.forest := by
  unfold semiOpt at d
  cases d with
  | skip more =>
    cases more with
    | word w tail => exact ⟨[],_,_,rfl,w,Statements.Semi.last (Summary.empty 1) (by decide) w,.inl rfl,tail,rfl⟩
  | take more =>
    cases more with
    | call m en sub check next =>
      have lic : Licensed _ .Expression _ _ _ _ := ⟨_,m,en,check,sub,rfl⟩
      cases next with
      | word w tail =>
        exact ⟨_,_,_,by rw [List.append_assoc,List.singleton_append],w,Statements.Semi.single lic rfl rfl (by decide) w,
          .inr ⟨_,_,lic⟩,tail,by rw [present lic];rfl⟩

def middle := semiOpt withIn finishOpt

theorem middleUnique (d : Der c env middle ts rest) (e : Der c env middle ts rest) :
    view d.forest = view e.forest := by
  unfold middle at d e
  obtain ⟨_,_,_,rfl,_,a,_,f,h⟩ := throughSemi d
  obtain ⟨_,_,_,eq,_,b,_,g,k⟩ := throughSemi e
  have cut := a.unique b eq
  cases (List.append_inj' cut rfl).1; rw [cut] at eq
  cases List.append_cancel_left eq
  exact h.trans (Eq.trans (by rw [(endOpt f).unique (endOpt g)]) k.symm)

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
