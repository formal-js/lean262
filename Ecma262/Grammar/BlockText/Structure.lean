module

public import Ecma262.Grammar.BlockText.Marks

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.BlockText

set_option maxRecDepth 4096

/-- A derivation fragment can be placed at any position and in any
parameter environment. Keep its complete forest separate from that of
the continuation so that the lexical and syntax spans agree exactly. -/
def Fragment (c : Config) (body : List Atom) (ts : Stream) : Prop :=
  ∀ ⦃ρ : Env⦄ ⦃rest : List Atom⦄ ⦃tail final : Stream⦄
    (k : Derivation c (productions c) ρ rest tail final),
    ∃ d : Derivation c (productions c) ρ (body ++ rest) (ts ++ tail) final,
    ∃ nodes : List Node, d.forest = nodes ++ k.forest ∧ nodes.all fullyRefined = true

def Builds (c : Config) (nt : NT) (ts : Stream) : Prop :=
  ∀ args, Fragment c [.call nt args] ts

variable {c : Config} {a b : List Atom} {ts us : Stream} {n : NT}

theorem Fragment.join (x : Fragment c a ts) (y : Fragment c b us) :
    Fragment c (a ++ b) (ts ++ us) := by
  intro ρ rest tail final k
  rw [List.append_assoc,List.append_assoc]
  obtain ⟨right,rs,hr,rr⟩ := y k
  obtain ⟨left,ls,hl,rl⟩ := x right
  exact ⟨left,ls ++ rs,by rw [hl,hr,List.append_assoc],by simp [rl,rr]⟩

theorem Fragment.word (c : Config) (p : CodePoint) : Fragment c [.word [p.val]] (input [p]) := by
  intro ρ rest tail final k
  exact ⟨.word (t := ⟨[p],false,[]⟩) rfl k,[.terminal (input [p])],rfl,rfl⟩

theorem Fragment.take {atom : Atom} (x : Fragment c [atom] ts) : Fragment c [.opt atom] ts := by
  intro ρ rest tail final k
  obtain ⟨d,ns,eq,ok⟩ := x k
  exact ⟨.take d,ns,eq,ok⟩

theorem Fragment.skip (c : Config) (atom : Atom) : Fragment c [.opt atom] [] := by
  intro ρ rest tail final k
  exact ⟨.skip k,[],rfl,rfl⟩

private theorem fold_all (nodes : List Node) (ok : nodes.all fullyRefined = true) :
    (Node.foldChildren (α := Bool)
      (fun node below => (Supplemental.request node).isNone && below.all id) nodes).all id := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨hx,ih hxs⟩

theorem Fragment.call (part : Fragment c a ts)
    (row : Rule.mk [] a .always ∈ productions c n)
    (absent : ∀ span ρ cs, Supplemental.request (.production n span ρ cs) = none) :
    Builds c n ts := by
  intro args ρ rest tail final k
  have witness := part (.done (ρ := bindArgs c ρ args) (ts := tail))
  rw [List.append_nil] at witness
  obtain ⟨sub,ns,eq,ok⟩ := witness
  simp only [List.append_nil, Derivation.forest] at eq
  refine ⟨.call (part := ts) row (by simp) sub rfl k,
    [.production n ts (bindArgs c ρ args) sub.forest],rfl,?_⟩
  rw [eq]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,fullyRefined,Node.fold,absent]
  exact fold_all ns ok

theorem Builds.parse (built : Builds c n ts) :
    ∃ d : Parse c n [] ts, fullyRefined (root d) = true := by
  have witness := built [] (.done (ρ := fun _ => false) (ts := []))
  rw [List.append_nil,List.append_nil] at witness
  obtain ⟨d,ns,eq,ok⟩ := witness
  refine ⟨d,?_⟩
  have single : d.forest = [root d] := by
    cases d with
    | call _ _ _ _ next =>
      cases next
      simp [root,Derivation.forest]
  simp only [Derivation.forest,List.append_nil] at eq
  rw [← eq,single] at ok
  simpa using ok

private def pass : List Argument := [.pass .Yield,.pass .Await,.pass .Return]
private def scriptArgs : List Argument := [.off .Yield,.off .Await,.off .Return]
private def moduleArgs : List Argument := [.off .Yield,.on .Await,.off .Return]

theorem emptyStatement (c : Config) : Builds c .Statement (input [59]) := by
  have empty : Builds c .EmptyStatement (input [59]) :=
    (Fragment.word c 59).call (.head _) (by intros; rfl)
  exact (empty []).call (.tail _ (.tail _ (.head _))) (by intros; rfl)

def Lists (c : Config) (ts : Stream) : Prop :=
  ts = [] ∨ Builds c .StatementList ts ∧ Builds c .ModuleItemList ts

theorem Lists.append (prev : Lists c ts) (stmt : Builds c .Statement us) :
    Lists c (ts ++ us) := by
  have item : Builds c .StatementListItem us :=
    (stmt pass).call (.head _) (by intros; rfl)
  have member : Builds c .ModuleItem us :=
    (item moduleArgs).call (.tail _ (.tail _ (.head _))) (by intros; rfl)
  right
  rcases prev with rfl | ⟨sl,ml⟩
  · exact ⟨(item pass).call (.head _) (by intros; rfl),
           (member []).call (.head _) (by intros; rfl)⟩
  · exact ⟨((sl pass).join (item pass)).call (.tail _ (.head _)) (by intros; rfl),
           ((ml []).join (member [])).call (.tail _ (.head _)) (by intros; rfl)⟩

theorem Lists.statement (body : Lists c ts) :
    Builds c .Statement (input [123] ++ ts ++ input [125]) := by
  have inside : Fragment c [.opt (.call .StatementList pass)] ts := by
    rcases body with rfl | ⟨sl,_⟩
    · exact Fragment.skip c _
    · exact (sl pass).take
  have block : Builds c .Block (input [123] ++ ts ++ input [125]) :=
    (((Fragment.word c 123).join inside).join (Fragment.word c 125)).call (.head _) (by intros; rfl)
  have statement : Builds c .BlockStatement (input [123] ++ ts ++ input [125]) :=
    (block pass).call (.head _) (by intros; rfl)
  exact (statement pass).call (.head _) (by intros; rfl)

theorem Balanced.lists (c : Config) {xs : Source} (h : Balanced xs) : Lists c (input xs) := by
  induction h with
  | nil => exact .inl rfl
  | semi _ prev => simpa [input] using prev.append (emptyStatement c)
  | block _ _ prev body => simpa [input] using prev.append body.statement

theorem Lists.script (ls : Lists c ts) : Builds c .Script ts := by
  have inside : Fragment c [.opt (.call .ScriptBody [])] ts := by
    rcases ls with rfl|⟨sl,_⟩
    · exact Fragment.skip c _
    · have body : Builds c .ScriptBody ts := (sl scriptArgs).call (.head _) (by intros; rfl)
      exact (body []).take
  exact inside.call (.head _) (by intros; rfl)

theorem Lists.module (ls : Lists c ts) : Builds c .Module ts := by
  have inside : Fragment c [.opt (.call .ModuleBody [])] ts := by
    rcases ls with rfl|⟨_,ml⟩
    · exact Fragment.skip c _
    · have body : Builds c .ModuleBody ts := (ml []).call (.head _) (by intros; rfl)
      exact (body []).take
  exact inside.call (.head _) (by intros; rfl)

end Ecma262.Grammar.BlockText
