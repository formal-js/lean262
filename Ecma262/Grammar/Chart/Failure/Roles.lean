module

public import Ecma262.Grammar.Chart.Prefix

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Failure
open ASI LexicalAudit

variable {c : Config} {goal : NT} {args : List Argument} {before after : Stream} {t : Token}
  {env : Env} {parent role : SemicolonRole}

private theorem optPath (d : Reaches c t rest env parent (a :: body) before role false kind) :
    Reaches c t rest env parent (.opt a :: body) before role false kind := by
  cases d with
  | word ok => exact .take (.word ok)
  | token ok => exact .take (.token ok)
  | take ok => exact .take (.take ok)
  | call r enabled check sub => exact .take (.call r enabled check sub)
  | prior past next =>
    obtain ⟨sub⟩ := past
    exact .prior ⟨.take sub⟩ next

/-- Syntax-level span checks other than always apply to exactly
one IdentifierName. For this case the current token ends the match. -/
private theorem prefix_ok (rule : syntaxRule nt r = true)
    (sub : Derivation c (productions c) env r.rhs ((before ++ t :: after) ++ rest) rest)
    (ok : r.check.holds c (spelling (before ++ t :: after)) = true) :
    acceptsPrefix c env r before t (after ++ rest) := by
  have syntaxCheck := (Bool.and_eq_true_iff.mp rule).2
  unfold acceptsPrefix
  cases h : r.check <;> rw [h] at syntaxCheck <;> try contradiction
  · trivial
  · have shape := (Bool.and_eq_true_iff.mp syntaxCheck).2
    split at shape <;> try contradiction
    rename_i rhs
    have noTail : after = [] := by
      rw [rhs] at sub
      generalize eq : (before ++ t :: after) ++ rest = input at sub
      cases sub with
      | @token _ _ _ _ _ _ x _ next =>
        cases next
        have one : before ++ t :: after = [x] := List.append_cancel_right eq
        have len := congrArg List.length one
        simp at len
        exact List.length_eq_zero_iff.mp (by omega)
    subst after
    rw [h] at ok
    exact ⟨by simpa using Nonempty.intro sub,ok⟩

/-- Follow the path to a particular token of a full grammar derivation.
In addition to reachability, retain its exact role, including the
ForStatement role inherited by a lexical declaration. At a nested call
the length of the subderivation's role list is its consumed span. -/
theorem token_role (d : Derivation c (productions c) env body ts rest)
    (ok : body.all syntaxAtoms = true) (outer : SemicolonRole)
    (split : ts = before ++ t :: (after ++ rest)) :
    ∃ role kind, (roles outer d)[before.length]? = some role ∧
      Reaches c t (after ++ rest) env outer body before role false kind := by
  induction d generalizing before after outer with
  | done =>
    have len := congrArg List.length split
    simp only [List.length_append,List.length_cons] at len
    omega
  | @word _ _ _ _ _ x text next ih =>
    cases before with
    | nil => cases split; exact ⟨_,_,rfl,.word text⟩
    | cons =>
      cases split
      obtain ⟨_,_,idx,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 outer rfl
      exact ⟨_,_,idx,.prior (part := [x]) ⟨.word text .done⟩ path⟩
  | @token _ _ _ _ _ _ x lex next _ ih =>
    cases before with
    | nil => cases split; exact ⟨_,_,rfl,.token ⟨lex⟩⟩
    | cons =>
      cases split
      obtain ⟨_,_,idx,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 outer rfl
      exact ⟨_,_,idx,.prior (part := [x]) ⟨.token lex .done⟩ path⟩
  | skip _ ih =>
    obtain ⟨_,_,idx,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 outer split
    exact ⟨_,_,idx,.prior (part := []) ⟨.skip .done⟩ path⟩
  | take _ ih =>
    obtain ⟨_,_,idx,path⟩ := ih ok outer split
    exact ⟨_,_,idx,optPath path⟩
  | look test _ ih =>
    obtain ⟨_,_,idx,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 outer split
    rw [split] at test
    exact ⟨_,_,idx,.prior (part := []) ⟨.look test .done⟩ path⟩
  | noLT same _ ih =>
    obtain ⟨_,_,idx,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 outer split
    rw [split] at same
    exact ⟨_,_,idx,.prior (part := []) ⟨.noLT same .done⟩ path⟩
  | @call nt r ρ params part tail body rest member enabled sub check next inner later =>
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp ok
    have count : (roles (childRole outer nt) sub).length = part.length := by
      have len := roles_count sub (childRole outer nt)
      rw [List.length_append] at len
      omega
    rw [roles]
    rcases List.append_eq_append_iff.mp split with ⟨front,eq,suf⟩|⟨middle,eq,suf⟩
    · subst before
      obtain ⟨_,_,idx,path⟩ := later more outer suf
      subst tail
      refine ⟨_,_,?_,.prior (part := part) ⟨.call member enabled sub check .done⟩ path⟩
      rw [List.length_append,List.getElem?_append_right (by omega),count,Nat.add_sub_cancel_left]
      exact idx
    · cases middle with
      | nil =>
        rw [List.append_nil] at eq
        subst part
        obtain ⟨role,kind,idx,path⟩ := later more outer (before := []) suf.symm
        simp at suf
        subst tail
        refine ⟨role,kind,?_,?_⟩
        · rw [List.getElem?_append_right (by omega),count,Nat.sub_self]
          exact idx
        · rw [← List.append_nil before]
          exact .prior (part := before) ⟨.call member enabled sub check .done⟩ path
      | cons x xs =>
        have rule := syntax_rule syn member
        obtain ⟨rfl,rem⟩ := List.cons.inj suf
        subst part
        rw [List.length_append,List.length_cons] at count
        rw [List.getElem?_append_left (by omega),rem]
        obtain ⟨_,_,idx,path⟩ := inner (Bool.and_eq_true_iff.mp rule).1 (childRole outer nt)
          (before := before) (after := xs) (by simp)
        exact ⟨_,_,idx,.call member enabled (prefix_ok rule sub check) path⟩
  | chars | char => contradiction


def Paths (c : Config) (goal : NT) (args : List Argument) (before tokens : Stream)
    (rs : List SemicolonRole) : Prop :=
  ∀ left t right role, tokens = left ++ t :: right → rs[left.length]? = some role →
    ∃ kind, atToken c goal args (before ++ left) t right role false kind

theorem full_paths (syn : syntactic goal = true) (d : Parse c goal args tokens) :
    Paths c goal args [] tokens (roles .other d) := by
  intro left t right role eq hit
  obtain ⟨used,kind,idx,path⟩ := token_role d (by simpa [syntaxAtoms] using syn) .other
    (before := left) (t := t) (after := right) (by simpa using eq)
  rw [hit] at idx
  cases idx
  exact ⟨kind,by simpa [atToken] using path⟩

theorem Paths.first (paths : Paths c goal args before (t :: tokens) (role :: rs)) :
    ∃ kind, atToken c goal args before t tokens role false kind := by
  simpa using paths [] t tokens role rfl rfl

theorem Paths.tail (paths : Paths c goal args before (t :: tokens) (role :: rs)) :
    Paths c goal args (before ++ [t]) tokens rs := by
  intro left u right r eq atIndex
  simpa only [List.append_assoc,List.singleton_append] using
    paths (t :: left) u right r (by rw [eq]; rfl) atIndex

/-- A role permitted at this position, assuming either the offending
token rule or the restricted token rule. The latter always has an
intervening line break. Only a do-while terminator may use the special
right-parenthesis case without a line break or closing brace. -/
def permitted (before : Stream) (rest : Stream) : Prefix.Filter := fun role _ =>
  match rest with
  | [] => insertSemicolon role (.endOfInput true)
  | next :: _ =>
    insertSemicolon role
      (.offending next.lineBefore (next.text == [125]) (afterRightParen before))

def CanInsert (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (t : Token) (after : Stream) : Prop :=
  Prefix.Reached c t after (permitted before after)
    ⟨fun _ => false,.other,[.call goal args],before,some false⟩

def Screen (c : Config) (goal : NT) (args : List Argument) :
    Stream → Stream → List Bool → Prop
  | _,[],[] => True
  | before,t::ts,false::mask => Screen c goal args (before ++ [t]) ts mask
  | before,t::ts,true::mask =>
    CanInsert c goal args before t ts ∧ Screen c goal args (before ++ [t]) ts mask
  | _,_,_ => False

theorem screen_of_steps (steps : Steps c goal args before xs tokens marks rs)
    (paths : Paths c goal args before tokens rs) : Screen c goal args before tokens marks := by
  induction steps with
  | finish => trivial
  | eof _ site =>
    obtain ⟨kind,reach⟩ := paths.first
    exact ⟨⟨_,false,kind,reach,site,rfl⟩,trivial⟩
  | copy _ _ ih => exact ih paths.tail
  | @insert prior next remaining role _ _ _ _ site _ ih =>
    obtain ⟨kind,reach⟩ := paths.first
    refine ⟨⟨_,false,kind,reach,?_,rfl⟩,?_⟩
    · cases site with
      | offending _ ok => exact ok
      | restricted _ ok =>
        simp only [insertSemicolon,Bool.and_eq_true] at ok
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ok.1,by simp [ok.2]⟩
    · rw [Screen,List.append_assoc]
      apply ih
      simpa only [List.append_assoc,List.singleton_append] using paths.tail.tail

abbrev RoleOracle (c : Config) (goal : NT) (args : List Argument) (ε : Type) :=
  (before : Stream) → (t : Token) → (after : Stream) →
    Except ε (Decidable (CanInsert c goal args before t after))

def roleTests (c : Config) (goal : NT) (args : List Argument) (fuel : Nat) :
    RoleOracle c goal args CheckFailure :=
  fun before t after => ask c goal args before t after (some false) (permitted before after) fuel

/-- Only inserted tokens require a grammar-path query. The prefix
includes all earlier inserted semicolons and the suffix includes all
later ones. Neither is replaced with a guessed continuation. -/
def checkRoles (oracle : RoleOracle c goal args ε) :
    (before tokens : Stream) → (marks : List Bool) →
      Except ε (Decidable (Screen c goal args before tokens marks))
  | _,[],[] => .ok (.isTrue trivial)
  | _,[],_::_ | _,_::_,[] => .ok (.isFalse (fun bad => bad))
  | before,t::ts,false::mask => checkRoles oracle (before ++ [t]) ts mask
  | before,t::ts,true::mask => do
    match ← oracle before t ts with
    | .isFalse no => return .isFalse (fun good => no good.1)
    | .isTrue yes =>
      match ← checkRoles oracle (before ++ [t]) ts mask with
      | .isFalse no => return .isFalse (fun good => no good.2)
      | .isTrue tail => return .isTrue ⟨yes,tail⟩

end Ecma262.Grammar.Chart.Failure
