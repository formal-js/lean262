module

public import Ecma262.Runtime.JSONAgreement.Rows

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAgreement.Series
open Grammar SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {t colon : Token} {ts part rest tail stop : Stream} {xs : List Node} {env : Env}

/-- A JSON property name begins with a double quote even if its
decoded String value is an IdentifierName. -/
def Quoted (t : Token) := ∃ more, t.text = 34 :: more

theorem quoted (start : JSONScript.Lexical.Starter t.text)
    (lex : Nonempty (Parse {} .StringLiteral [] (input t.text))) : Quoted t := by
  obtain ⟨p,ps,eq,hp⟩ := start
  rw [eq] at lex
  open JSONScript.Lexical in
    have yes := starts_lexical (nt := .StringLiteral) (rest := []) hp lex
    have table : starts.all (fun n => !possible .StringLiteral n || n == 34) := by decide +kernel
    have q : p.val = 34 := beq_iff_eq.mp
      ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp table _ hp)).resolve_left (by simp [yes]))
    exact ⟨ps,by rw [eq,show p = 34 from Fin.ext q]⟩

private def forbidden : List NT :=
  [.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,.PrivateIdentifier,
   .Identifier,.IdentifierReference,.CoverInitializedName,.ComputedPropertyName,.GeneratorMethod,
   .AsyncGeneratorMethod,.AsyncMethod,.NumericLiteral,.DecimalLiteral,.DecimalBigIntegerLiteral,
   .DecimalIntegerLiteral,.NonDecimalIntegerLiteral,.LegacyOctalIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.HexIntegerLiteral,.OctalIntegerLiteral,.BinaryIntegerLiteral,
   .DecimalDigit,.NonZeroDigit]

private theorem closed : ParseFailure.Closed {} forbidden 34 := rfl

private def choices (nt : NT) :=
  (productions {} nt).filter fun r => !ParseFailure.excludesFirst forbidden 34 r.rhs

private theorem allowed (quoted : Quoted t) (row : r ∈ productions {} nt)
    (d : Derivation {} (productions {}) env r.rhs (part ++ rest) rest)
    (eq : part ++ rest = t :: tail) : r ∈ choices nt := by
  obtain ⟨_,head⟩ := quoted
  refine List.mem_filter.mpr ⟨row,?_⟩
  cases h : ParseFailure.excludesFirst forbidden 34 r.rhs
  · rfl
  · exact (ParseFailure.Closed.noStart closed d h eq head).elim

private theorem name (start : Quoted t)
    (ok : Licensed {} .PropertyName env part rest xs)
    (eq : part ++ rest = t :: tail) :
    rest = tail ∧ ∃ p : Parse {} .StringLiteral [] (input t.text),
      xs = [.production .LiteralPropertyName [t] clear [.token .StringLiteral t p.forest]] := by
  obtain ⟨r,row,_,_,d,rfl⟩ := ok
  have mem : r ∈ [⟨[],[.call .LiteralPropertyName []],.always⟩] := allowed start row d eq
  cases List.mem_singleton.mp mem
  obtain ⟨_,shape,r',row',_,_,lex,rfl⟩ := singleCall d
  have mem' : r' ∈ [⟨[],[.token .StringLiteral []],.always⟩] := allowed start row' lex eq
  cases List.mem_singleton.mp mem'
  rw [shape]
  clear shape d
  generalize e : part ++ rest = src at lex
  rw [eq] at e
  cases e
  cases lex with
  | token sub next =>
    cases next
    have same := List.append_cancel_right (show part ++ rest = [t] ++ rest from eq)
    subst part
    exact ⟨rfl,sub,rfl⟩

private theorem method (start : Quoted t) (mark : colon.text.map Fin.val = [58])
    (ok : Licensed {} .MethodDefinition env part rest xs)
    (eq : part ++ rest = t :: colon :: tail) : False := by
  obtain ⟨r,row,_,_,d,_⟩ := ok
  have mem : r ∈ [⟨[],[.call .ClassElementName forward,.word [40],
      .call .UniqueFormalParameters [.off .Yield,.off .Await],.word [41],.word [123],
      .call .FunctionBody [.off .Yield,.off .Await],.word [125]],.always⟩] :=
    allowed start row d eq
  cases List.mem_singleton.mp mem
  generalize e : part ++ rest = src at d
  rw [eq] at e
  cases d with
  | @call _ r _ _ _ _ _ _ m _ sub _ next =>
    have one : r ∈ [⟨[],[.call .PropertyName forward],.always⟩] := allowed start m sub e.symm
    cases List.mem_singleton.mp one
    obtain ⟨_,_,property⟩ := singleCall sub
    have endAt := (name start property e.symm).1
    cases next with
    | word l _ =>
      cases endAt
      rw [mark] at l
      contradiction

private theorem assignment {start : Stream} (value : ValueAt ts stop)
    (d : Derivation {} (productions {}) env [.call .AssignmentExpression inArgs] start rest)
    (eq : start = ts ++ stop) : rest = stop ∧ ∃ kids,
      d.forest = [.production .AssignmentExpression ts (bindArgs {} env inArgs) kids] ∧
      Licensed {} .AssignmentExpression (bindArgs {} env inArgs) ts stop kids := by
  cases d with
  | call a b child c done =>
    cases done
    have last := value.stops ⟨_,a,b,c,child,rfl⟩ eq
    subst rest
    cases List.append_cancel_right eq
    exact ⟨rfl,_,rfl,_,a,b,c,child,rfl⟩

private theorem property (start : Quoted t) (mark : colon.text.map Fin.val = [58])
    (value : ValueAt ts stop) (ok : Licensed {} .PropertyDefinition env part rest xs)
    (eq : part ++ rest = t :: colon :: (ts ++ stop)) :
    rest = stop ∧ ∃ (p : Parse {} .StringLiteral [] (input t.text)) (kids : List Node),
      xs = [.production .PropertyName [t] (bindArgs {} env forward)
        [.production .LiteralPropertyName [t] clear [.token .StringLiteral t p.forest]],
        .terminal [colon],.production .AssignmentExpression ts (bindArgs {} env inArgs) kids] ∧
      Licensed {} .AssignmentExpression (bindArgs {} env inArgs) ts stop kids := by
  obtain ⟨r,row,_,_,d,rfl⟩ := ok
  have mem : r ∈ [⟨[],[.call .PropertyName forward,.word [58],
      .call .AssignmentExpression inArgs],.always⟩,
      ⟨[],[.call .MethodDefinition forward],.always⟩] := allowed start row d eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · generalize e : part ++ rest = src at d
    rw [eq] at e
    cases d with
    | @call _ _ _ _ key _ _ _ m en sub ck next =>
      obtain ⟨endAt,p,shape⟩ := name start ⟨_,m,en,ck,sub,rfl⟩ e.symm
      cases next with
      | word _ after =>
        cases endAt
        have same := List.append_cancel_right
          (show [t] ++ (colon :: (ts ++ stop)) = key ++ (colon :: (ts ++ stop)) from e)
        subst key
        obtain ⟨last,_,exp,ok⟩ := assignment value after rfl
        exact ⟨last,p,_,by simp only [Derivation.forest,shape,exp],ok⟩
  · obtain ⟨_,_,candidate⟩ := singleCall d
    exact (method start mark candidate eq).elim

theorem member (start : Quoted t) (mark : colon.text.map Fin.val = [58])
    (value : ValueAt ts stop) : Item true (t :: colon :: ts) stop := by
  constructor
  · obtain ⟨_,eq⟩ := start
    exact ⟨t,_,rfl,by simp [eq,show (34 : CodePoint).val = 34 by rfl]⟩
  · intro env part rest xs ok eq
    exact (property start mark value ok eq).1
  · intro xs ys x y a b first second
    obtain ⟨_,p,_,rfl,left⟩ := property start mark value a rfl
    obtain ⟨_,q,_,rfl,right⟩ := property start mark value b rfl
    obtain ⟨_,rfl,u⟩ := kids_refine first rfl
    obtain ⟨_,rfl,v⟩ := kids_refine second rfl
    obtain ⟨_,_,rfl,keyA,restA⟩ := u.split
    obtain ⟨_,_,rfl,keyB,restB⟩ := v.split
    obtain ⟨_,rfl,lastsA⟩ := restA.mark
    obtain ⟨_,rfl,lastsB⟩ := restB.mark
    obtain ⟨_,rfl,lastA⟩ := lastsA.single
    obtain ⟨_,rfl,lastB⟩ := lastsB.single
    have single (d : Parse {} .StringLiteral [] (input t.text)) : d.forest = [root d] := by
      generalize input t.text = src at d
      cases d with | call _ _ _ _ next => cases next; simp [root,Derivation.forest]
    have same := tokenUnique {} (nt := .StringLiteral) (by unfold TokenCategory; decide) _ p q
    have inn : bindArgs {} (environment true) inArgs = inner := by funext p;cases p <;> rfl
    rw [inn] at left right lastA lastB
    rw [value.unique left right lastA lastB]
    obtain ⟨_,rfl,a',readyA⟩ := one keyA
    obtain ⟨_,rfl,b',readyB⟩ := one keyB
    have firstName : FullyRefines {} (.production .LiteralPropertyName [t] clear
        [.token .StringLiteral t p.forest]) _ := ⟨a',readyA⟩
    have secondName : FullyRefines {} (.production .LiteralPropertyName [t] clear
        [.token .StringLiteral t q.forest]) _ := ⟨b',readyB⟩
    obtain ⟨_,rfl,s,_⟩ := one firstName
    obtain ⟨_,rfl,z,_⟩ := one secondName
    change Refines {} (.token _ _ _) _ at s z
    cases s; cases z
    rw [single p,single q,same]

end Ecma262.Runtime.JSONAgreement.Series
