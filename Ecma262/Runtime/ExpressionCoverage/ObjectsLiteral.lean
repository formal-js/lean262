module

public import Ecma262.Runtime.ExpressionCoverage.ObjectsBuild
public import Ecma262.Runtime.LiteralAudit.Token

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Objects
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization.Layouts
open StatementAudit.Bindings (Retained Row)
open ObjectLiteralAudit (Origin Entry SourceList symbols Build namePart itemPart listPart)
open LiteralObjects

set_option maxRecDepth 12288
set_option maxHeartbeats 2200000

variable {c : Config} {ctx : Context} {k j : NT} {x y z top : Node} {xs ys : List Node}
    {ts us a b w : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool} {e : Syntax.Expr}
    {d : IR.Property} {ds : List IR.Property} {name : IR.PropName}

variable {t : Token}

def keyKinds := [NT.IdentifierName,.StringLiteral,.NumericLiteral]

inductive Lexeme (c : Config) : Node → Prop
  | token {nt : NT} {t : Token} (m : nt ∈ keyKinds) (p : Parse c nt [] (input t.text)) :
      Lexeme c (.production .LiteralPropertyName span env [.token nt t [root p]])

private theorem atom (span : Stream) (m : k ∈ keyKinds)
    (d : Derivation c (productions c) ρ [.token k []] ts us) :
    Lexeme c (.production .LiteralPropertyName span ρ d.forest) := by
  cases d with
  | token sub last =>
    cases last
    obtain ⟨p,eq⟩ := Ecma262.Runtime.LiteralAudit.lexical_node sub
    simp only [Derivation.forest,eq]
    exact .token m p

private theorem initial (p : SourceAgreement.Localization.Licensed c .LiteralPropertyName ρ ts us xs) :
    Lexeme c (.production .LiteralPropertyName ts ρ xs) := by
  obtain ⟨row,m,_,_,d,rfl⟩ := p
  change row ∈ rulesLiteralPropertyName at m
  simp only [rulesLiteralPropertyName,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact atom ts (by decide) d

private theorem keep (h : Lexeme c x) (step : Refines c x y) (mask : List Bool) :
    Lexeme c (restoreSpans mask y) := by
  cases h with
  | @token span env nt tok m p =>
    generalize eq : [Node.token nt tok [root p]] = xs at step
    cases step with
    | unchanged => cases eq; exact .token m p
    | production children =>
      cases eq
      cases children with
      | cons first last => cases first; cases last; exact .token m p
    | assignment _ _ use => simp [Supplemental.assignmentContext] at use

theorem lexeme (p : Retained c .LiteralPropertyName x) : Lexeme c x := by
  cases p with | make lic step mask => exact keep (initial lic) step mask

def LiteralKey (ctx : Context) (path : List Nat) (x : Node) (a : Stream) (σ : Env) :=
  ∃ key, Gives ctx path x (namePart key) ∧ Origin ctx.realm (.production .PropertyName a σ [x]) key

theorem named (p : Input ctx .LiteralPropertyName
    (.production .LiteralPropertyName ts ρ [.token .IdentifierName t xs])) :
    LiteralKey ctx path (.production .LiteralPropertyName ts ρ [.token .IdentifierName t xs]) a σ := by
  have valid := (valid_sub p (by decide) (.head _)).here.2
  cases read : identifierCodePoints (.token .IdentifierName t xs) with
  | none => simp only [ExpressionErrors.checkPrimary,read] at valid; contradiction
  | some ps =>
    have token : Gives ctx (0::path) (.token .IdentifierName t xs)
        (.part (Syntax.publicName (ps.flatMap UTF16.encode))) := by
      change (do return ofPart (← Syntax.token ctx.realm ctx.cfg .IdentifierName
        (.token .IdentifierName t xs))) = _
      simp only [Syntax.token,read,Bind.bind,Except.bind,pure,Except.pure]
      unfold Syntax.publicName
      split <;> rfl
    exact ⟨_,one (by decide) token .identifier,.identifier read⟩


theorem quoted (parse : Parse ctx.grammar .StringLiteral [] (input t.text))
    (p : Input ctx .LiteralPropertyName
      (.production .LiteralPropertyName ts ρ [.token .StringLiteral t [root parse]])) :
    LiteralKey ctx path (.production .LiteralPropertyName ts ρ [.token .StringLiteral t [root parse]]) a σ := by
  obtain ⟨_,eq,hit⟩ := LiteralAudit.lexical t parse
  obtain ⟨units,_,read⟩ := LiteralAudit.string hit
  have spell : stringUnits (root parse) = some units := by rw [eq];exact read
  have check := (valid_sub p (by decide) (.head _)).here.2
  have valid : validString ctx.cfg.strict (root parse) = true := by
    have h : StrictMode.mode ctx.cfg.strict (.token .StringLiteral t [root parse]) =
        ctx.cfg.strict := by cases ctx.cfg.strict <;> rfl
    simp only [ExpressionErrors.checkPrimary,h,LiteralAudit.string_valid] at check
    split at check <;> first | assumption | contradiction
  have token : Gives ctx (0::path) (.token .StringLiteral t [root parse])
      (ofPart (Syntax.result (SourceBounds.codeOf units))) := by
    change (do return ofPart (← Syntax.token ctx.realm ctx.cfg .StringLiteral
      (.token .StringLiteral t [root parse]))) = _
    rw [SourceBounds.string_program ctx.cfg t parse spell valid]
    rfl
  refine ⟨_,?_,.quoted spell⟩
  unfold SourceBounds.codeOf fromUnits at token
  unfold ObjectLiteralAudit.decoded
  split
  · next h => simp only [h,dite_true] at token; exact one (by decide) token .string
  · next h => simp only [h,dite_false] at token; exact one (by decide) token .unavailable

theorem numericKind (form : LiteralAudit.NumericMeaning codes f) (choice : NumericText.Choice) :
    (∃ n, f choice = .number n) ∨ (∃ z, f choice = .bigint z) := by
  cases form <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩

theorem numeric (parse : Parse ctx.grammar .NumericLiteral [] (input t.text))
    (p : Input ctx .LiteralPropertyName
      (.production .LiteralPropertyName ts ρ [.token .NumericLiteral t [root parse]])) :
    LiteralKey ctx path (.production .LiteralPropertyName ts ρ [.token .NumericLiteral t [root parse]]) a σ := by
  obtain ⟨_,eq,hit⟩ := LiteralAudit.lexical t parse
  obtain ⟨f,form,read⟩ := LiteralAudit.numeric hit.read
  have spell : numericValue ctx.realm.options.roundUp (root parse) = some (f ctx.realm.options.roundUp) :=
    by rw [eq];exact read _
  have check := (valid_sub p (by decide) (.head _)).here.2
  have valid : validNumeric ctx.cfg.strict (root parse) = true := by
    have h : StrictMode.mode ctx.cfg.strict (.token .NumericLiteral t [root parse]) =
        ctx.cfg.strict := by cases ctx.cfg.strict <;> rfl
    simp only [ExpressionErrors.checkPrimary,h,LiteralAudit.numeric_valid] at check
    split at check <;> first | assumption | contradiction
  have token : Gives ctx (0::path) (.token .NumericLiteral t [root parse])
      (ofPart (Syntax.result (Syntax.literalCode (.token .NumericLiteral t [root parse])
        (f ctx.realm.options.roundUp)))) := by
    change (do return ofPart (← Syntax.token ctx.realm ctx.cfg .NumericLiteral
      (.token .NumericLiteral t [root parse]))) = _
    simp only [Syntax.token,literalValue,LiteralAudit.numeric_valid,LiteralAudit.number_free parse,
      valid,spell]
    rfl
  have decimal {ds : List Nat}
      (dd : Syntax.decimalDigits (.token .NumericLiteral t [root parse]) = some ds) :
      (NumericText.decimalNumber ctx.realm.options.roundUp ds).map Value.number =
        some (f ctx.realm.options.roundUp) :=
    (Syntax.decimal_numeric dd _).symm.trans spell
  rcases numericKind form ctx.realm.options.roundUp with ⟨n,value⟩|⟨z,value⟩
  · rw [value] at spell token decimal
    cases dd : Syntax.decimalDigits (.token .NumericLiteral t [root parse]) with
    | none =>
      simp only [Syntax.literalCode,dd] at token
      exact ⟨_,one (by decide) token .number,.number spell⟩
    | some ds =>
      simp only [Syntax.literalCode,dd] at token
      exact ⟨_,one (by decide) token .decimal,.decimal dd⟩
  · rw [value] at spell token decimal
    cases dd : Syntax.decimalDigits (.token .NumericLiteral t [root parse]) with
    | none =>
      simp only [Syntax.literalCode,dd] at token
      exact ⟨_,one (by decide) token .bigint,.bigint spell⟩
    | some ds =>
      have h := decimal dd
      cases e : NumericText.decimalNumber ctx.realm.options.roundUp ds <;> simp_all

theorem literal (p : Input ctx .LiteralPropertyName x) : LiteralKey ctx path x a σ := by
  cases lexeme p.generated with
  | token m parse =>
    simp only [keyKinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact named p
    · exact quoted parse p
    · exact numeric parse p

end Ecma262.Runtime.ExpressionCoverage.Objects
