module

public import Ecma262.Grammar.StatementEarlyAuditSites

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.StatementEarlyAudit
open StrictMode SourceCode StatementErrors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def CatchNames (legacy : Bool) (param block : Node) : Prop :=
  ∃ names, boundNames param = .ok names ∧ names.Nodup ∧
    ∃ locals, lexicallyDeclaredNames block = .ok locals ∧ Separated names locals ∧
      ((legacy = true ∧ (direct param .BindingIdentifier).isSome = true) ∨
        ∃ vars, varDeclaredNames block = .ok vars ∧ Separated names vars)

/-- The parameter can be absent, a single binding, or a pattern.
Strict mode does not mask the optional web catch exception. The local
check need not even inspect the var names when it applies. -/
def CatchOK (legacy : Bool) (n : Node) : Prop :=
  match n with
  | .production .Catch _ _ [_,.production .Block ..] => True
  | .production .Catch _ _ [_,_,p@(.production .CatchParameter ..),_,b@(.production .Block ..)] =>
    CatchNames legacy p b
  | _ => False

theorem catch_names (n : Node) (legacy : Bool) :
    checkCatch legacy n = .ok () ↔ CatchOK legacy n := by
  unfold checkCatch CatchOK
  split
  · exact iff_of_true rfl True.intro
  · rename_i p q kw lp pts pr px rp ts r xs
    let param := Node.production .CatchParameter pts pr px
    let body := Node.production .Block ts r xs
    unfold CatchNames
    cases bound : boundNames param with
    | error err =>
      unfold param at bound
      simp [bound,Bind.bind,Except.bind]
    | ok names =>
      unfold param at bound
      simp only [bound,Bind.bind,Except.bind,Except.ok.injEq,exists_eq_left']
      by_cases unique : names.Nodup
      · simp only [unique,true_and,ite_true]
        cases loc : lexicallyDeclaredNames body with
        | error err =>
          simp
        | ok locals =>
          simp only [Except.ok.injEq,exists_eq_left']
          have sep (ys : List JSString) : Separated names ys ↔ names.any ys.contains = false := by
            simp [Separated]
          simp only [sep,← Bool.and_eq_true]
          cases atLocal : names.any locals.contains
          · simp only [Bool.false_eq_true,ite_false,true_and]
            split
            · rename_i yes; exact iff_of_true rfl (.inl yes)
            · rename_i no
              cases vars : varDeclaredNames body with
              | error err =>
                simp [no]
              | ok rest =>
                simp only [no,Bool.false_eq_true,false_or,Except.ok.injEq,exists_eq_left']
                cases names.any rest.contains
                · exact iff_of_true rfl rfl
                · exact iff_of_false (fun h => nomatch h) (fun h => nomatch h)
          · exact iff_of_false (fun h => nomatch h) (fun h => nomatch h.1)
      · simp only [unique,false_and,ite_false,iff_false]; exact fun h => nomatch h
  · apply iff_of_false (fun h => nomatch h)
    rename_i short long
    split
    · exact fun _ => short _ _ _ _ _ _ rfl
    · exact fun _ => long _ _ _ _ _ _ _ _ _ _ _ rfl
    · exact id

/-- A name actually shared by a simple catch binding and a var-scoped
declaration of its body. For example, the variable declaration may be
inside a nested block of the catch clause. -/
def CatchConflict (n : Node) : Prop :=
  match n with
  | .production .Catch _ _ [_,_,p@(.production .CatchParameter ..),_,b@(.production .Block ..)] =>
    (direct p .BindingIdentifier).isSome = true ∧
      ∃ names vars x, boundNames p = .ok names ∧ varDeclaredNames b = .ok vars ∧
        x ∈ names ∧ x ∈ vars
  | _ => False

private theorem narrow {n : Node}
    (live : ∀ b ∈ n.children, b.symbol = some .Block → ∃ vars, varDeclaredNames b = .ok vars) :
    checkCatch false n = .ok () ↔ checkCatch true n = .ok () ∧ ¬CatchConflict n := by
  rw [catch_names,catch_names]
  unfold CatchOK
  split
  · exact iff_of_true True.intro ⟨True.intro,id⟩
  · rename_i p q kw lp pts pr px rp ts r xs
    let param := Node.production .CatchParameter pts pr px
    let body := Node.production .Block ts r xs
    obtain ⟨vars,read⟩ := live body (by simp [Node.children,body]) rfl
    change CatchNames false param body ↔ CatchNames true param body ∧
      ¬ ((direct param .BindingIdentifier).isSome = true ∧
        ∃ names rest x, boundNames param = .ok names ∧ varDeclaredNames body = .ok rest ∧
          x ∈ names ∧ x ∈ rest)
    constructor
    · rintro ⟨ns,ok,nodup,locals,decl,sep,⟨bad,_⟩|free⟩
      · contradiction
      refine ⟨⟨_,ok,nodup,_,decl,sep,.inr free⟩,?_⟩
      obtain ⟨ys,v,disjoint⟩ := free
      rintro ⟨_,names,rest,x,bound,got,a,b⟩
      cases ok.symm.trans bound
      cases v.symm.trans got
      exact disjoint x a b
    · rintro ⟨⟨ns,ok,nodup,locals,decl,sep,reason⟩,none⟩
      refine ⟨_,ok,nodup,_,decl,sep,.inr ?_⟩
      rcases reason with ⟨_,simple⟩|free
      · exact ⟨vars,read,fun x a b => none ⟨simple,_,_,x,ok,read,a,b⟩⟩
      exact free
  · exact iff_of_false id And.left

private theorem same_node {cfg : Config} {web : Bool} {n : Node}
    (other : n.symbol ≠ some .Catch) :
    validStatementNode cfg web false n = validStatementNode cfg web true n := by
  unfold validStatementNode
  generalize n.symbol = sym at *
  cases sym with
  | none => rfl
  | some t => cases t <;> first | rfl | contradiction

private theorem conflict_catch {n : Node} (witness : CatchConflict n) : n.symbol = some .Catch := by
  unfold CatchConflict at witness
  split at witness <;> first | rfl | contradiction

theorem local_catch {n : Node} {cfg : Config} {web : Bool}
    (live : ∀ b ∈ n.children, b.symbol = some .Block → ∃ vars, varDeclaredNames b = .ok vars) :
    Local cfg web false n ↔ Local cfg web true n ∧ ¬CatchConflict n := by
  unfold Local
  by_cases tag : n.symbol = some .Catch
  · have whenCatch (policy : Bool) :
        validStatementNode cfg web policy n = checkCatch policy n := by
      unfold validStatementNode
      rw [tag]
    rw [whenCatch,whenCatch,narrow live]
    exact ⟨fun ⟨⟨ok,no⟩,rest⟩ => ⟨⟨ok,rest⟩,no⟩,fun ⟨⟨ok,rest⟩,no⟩ => ⟨⟨ok,no⟩,rest⟩⟩
  rw [same_node tag]
  exact (and_iff_left (fun c => tag (conflict_catch c))).symm

theorem Site.child {outer pending strict : Bool} {tree n child : Node}
    (seen : Site outer pending tree strict n) (mem : child ∈ n.children) :
    ∃ mode, Site outer pending tree mode child := by
  induction seen with
  | here => exact ⟨_,.descend mem .here⟩
  | descend edge _ ih =>
    obtain ⟨_,sub⟩ := ih mem
    exact ⟨_,.descend edge sub⟩

def CatchFree (cfg : Config) (tree : Node) : Prop :=
  ∀ strict n, Site (inherited cfg tree) false tree strict n → ¬CatchConflict n

theorem statements_catch {tree : Node} (complete : fullyRefined tree = true)
    (cfg : Config) (web : Bool) :
    validStatements cfg web false tree = .ok () ↔
      validStatements cfg web true tree = .ok () ∧ CatchFree cfg tree := by
  rw [valid_statements complete,valid_statements complete]
  have vars {policy : Bool} (all : ∀ strict n, Site (inherited cfg tree) false tree strict n →
      Local {cfg with strict} web policy n) {strict n}
      (site : Site (inherited cfg tree) false tree strict n) :
      ∀ b ∈ n.children, b.symbol = some .Block → ∃ xs, varDeclaredNames b = .ok xs := by
    intro b mem tag
    obtain ⟨mode,block⟩ := site.child mem
    obtain ⟨_,_,xs,ok,_⟩ := (block_node (.inl tag)).mp (all mode b block).1
    exact ⟨xs,ok⟩
  constructor
  · intro ok
    exact ⟨fun _ _ pos => ((local_catch (vars ok pos)).mp (ok _ _ pos)).1,
      fun _ _ pos => ((local_catch (vars ok pos)).mp (ok _ _ pos)).2⟩
  · rintro ⟨ok,free⟩ _ _ site
    exact (local_catch (vars ok site)).mpr ⟨ok _ _ site,free _ _ site⟩

def codeConfig (entry : Entry) (f : Features) (n : Node) :=
  {entry.config f with strict := entry.origin.initial n}

private theorem errors_catch {n : Node} (complete : fullyRefined n = true) (entry : Entry)
    (f : Features) :
    check entry {f with catchVariables := false} n = .ok () ↔
      check entry {f with catchVariables := true} n = .ok () ∧ CatchFree (codeConfig entry f n) n := by
  unfold check checkMode
  change (do checkTreeMode (codeConfig entry f n) {f with catchVariables := false} n false
             checkTopLevel entry n : ModuleResult Unit) = .ok () ↔
    (do checkTreeMode (codeConfig entry f n) {f with catchVariables := true} n false
        checkTopLevel entry n : ModuleResult Unit) = .ok () ∧ _
  simp only [checkTreeMode,Supplemental.normalize_complete complete,complete,ite_true,sequence,
    statements_catch complete,and_assoc]
  exact (and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨x,y,z⟩ => ⟨y,z,x⟩,fun ⟨x,y,z⟩ => ⟨z,x,y⟩⟩)

/-- Characterization on the actual accepted-source relation. Even for
modules and strict eval, switching just the catch-variable policy can
make a difference only at an actual simple parameter/var intersection.
All other features and the refined derivation remain fixed. -/
theorem accepted_catch (entry : Entry) (f : Features) (src : Source) (n : Node) :
    Accepted entry {f with catchVariables := false} src n ↔
      Accepted entry {f with catchVariables := true} src n ∧ CatchFree (codeConfig entry f n) n := by
  constructor
  · intro good
    have checked := (errors_catch good.parsed.complete entry f).mp good.errors
    exact ⟨⟨good.parsed,checked.1,good.patterns⟩,checked.2⟩
  · rintro ⟨good,free⟩
    exact ⟨good.parsed,(errors_catch good.parsed.complete entry f).mpr ⟨good.errors,free⟩,good.patterns⟩

end Ecma262.Grammar.StatementEarlyAudit
