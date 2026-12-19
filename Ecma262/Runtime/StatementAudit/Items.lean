module

public import Ecma262.Runtime.StatementAudit.Names

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit

/-- Direct items only. A declaration within a nested block is not an
item of the surrounding script. The path is relative to its source. -/
inductive Direct : Node → List Nat → Node → List Nat → Prop where
  | first : Direct (.production .StatementList ts ρ [x]) path x (0::path)
  | prior (found : Direct prefixList (0::path) x atItem) :
      Direct (.production .StatementList ts ρ [prefixList,last]) path x atItem
  | last : Direct (.production .StatementList ts ρ [prefixList,x]) path x (1::path)

variable {c cfg : Config} {r : Realm} {opts : Options} {path : List Nat}
    {x y : Node} {sites : List Site} {s : Site} {part : ScriptBody} {parts : List ScriptBody}
    {ts us : Grammar.Stream} {ρ σ : Env}

/-- The remaining translation obligations are local to each item. Names
are compared with its top-level static semantics, including labelled
functions and hoistable declarations. -/
def Local (r : Realm) (opts : Options) (cfg : Config) (y : Node) (s : Site) : Prop :=
  ∃ part : ScriptBody, compile r opts s.tree s.path cfg s.tail = .ok (.body part) ∧
    Matches y [part] ∧ part.freeBreak = false ∧ part.freeContinue = false ∧ part.usingDecl = false

def Each (r : Realm) (opts : Options) (cfg c : Config) (x : Node) (path : List Nat) :=
  ∀ y atItem s, Direct x path y atItem →
    Focus c .StatementListItem y atItem false s → Local r opts cfg y s

def closed (parts : List ScriptBody) :=
  ∀ p ∈ parts, p.freeBreak = false ∧ p.freeContinue = false ∧ p.usingDecl = false

theorem Order.append {sites : List Site}
    (prev : sites.mapM (read r opts cfg) = .ok parts)
    (one : compile r opts s.tree s.path cfg s.tail = .ok (.body part)) :
    (sites ++ [s]).mapM (read r opts cfg) = .ok (parts ++ [part]) := by
  have end' : read r opts cfg s = .ok part := decode_iff.mpr one
  simp only [List.mapM_append,List.mapM_cons,List.mapM_nil,prev,end']
  rfl

theorem Order.assemble {t : Bool} (form : Order c x path t sites)
    (leaves : Each r opts cfg c x path) (off : t = false) :
    ∃ parts, sites.mapM (read r opts cfg) = .ok parts ∧ Matches x parts ∧ closed parts := by
  induction form with
  | first one =>
    subst_vars
    obtain ⟨p,ok,names,good⟩ := leaves _ _ _ .first one
    exact ⟨[p],compiled_iff.mpr (.cons ok .nil),.first one names,by simpa [closed] using good⟩
  | more prior item ih =>
    subst_vars
    obtain ⟨ps,ok,names,good⟩ := ih (fun y i s found => leaves y i s (.prior found)) rfl
    obtain ⟨p,end',last,extra⟩ := leaves _ _ _ .last item
    exact ⟨ps ++ [p],Order.append ok end',.more prior item names last,
      by simpa only [closed,List.forall_mem_append,List.forall_mem_singleton] using And.intro good extra⟩

theorem closed.flags (clean : closed parts) :
    (ScriptBody.list parts).freeBreak = false ∧
    (ScriptBody.list parts).freeContinue = false ∧ (ScriptBody.list parts).usingDecl = false := by
  simp only [ScriptBody.list,List.any_eq_false,← Bool.eq_false_iff]
  exact ⟨fun p m => (clean p m).1,fun p m => (clean p m).2.1,fun p m => (clean p m).2.2⟩

theorem Direct.containsUsing_false {x y : Node} {path loc : List Nat} (d : Direct x path y loc)
    (no : StatementErrors.containsUsing x = false) : StatementErrors.containsUsing y = false := by
  induction d with
  | first =>
    change (StatementErrors.containsUsing _ || false) = false at no
    exact (Bool.or_eq_false_iff.mp no).1
  | prior _ ih =>
    apply ih
    change (StatementErrors.containsUsing _ || (StatementErrors.containsUsing _ || false)) = false at no
    exact (Bool.or_eq_false_iff.mp no).1
  | last =>
    change (StatementErrors.containsUsing _ || (StatementErrors.containsUsing _ || false)) = false at no
    exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp no).2).1

end Ecma262.Runtime.StatementAudit
