module

public import Ecma262.Runtime.DynamicEarlyAuditChildren
public import Ecma262.Runtime.DynamicEarlyAuditFragment
public import Ecma262.Runtime.DynamicEarlyAuditShapeOffsets

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode ASI SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A lexical and ASI certificate on a specified slice of the enclosing
token stream. It asserts no equality of parse trees or early errors. -/
def Window (c : Config) (goal : NT) (args : List Argument) (src : Source)
    (tokens : Grammar.Stream) (mask : List Bool) : Prop :=
  ∃ gs original, Lexed c goal args [] (goal == .Script || goal == .Module) [] gs src original
    (mask.take tokens.length) ∧ ∃ p : Parse c goal args tokens,
    Steps c goal args [] original tokens (mask.take tokens.length) (roles .other p)

theorem Window.agree (win : Window c nt args src tokens mask)
    (syn : LexicalAudit.syntactic nt = true) (internal : Reachable.external nt = false)
    (lic : Licensed c nt (fragmentEnv c args) tokens (t :: suffix) children)
    (close : Delimiter.Closing t)
    (nested : FullyRefines c (.production nt tokens (fragmentEnv c args) children) x)
    (separate : RefinedText c nt args src y) : restoreSpans mask x = y := by
  obtain ⟨_,_,lex,p,steps⟩ := win
  obtain ⟨q,_,_,ref,rfl⟩ := (LexicalDeterminism.fixed_stream syn lex p steps).mp separate
  have eq := Delimiter.same_fragment syn internal lic close nested q ref
  subst x
  apply DynamicEarlyAuditMask.same_window ((SourceAgreement.spanned_root q).refines ref.refines)
  rw [←ref.refines.span,root_span,List.take_take,Nat.min_self]

variable {c : Config} {k : DynamicKind} {out : Grammar.Stream}
    {texts : List JSString} {text : JSString} {s : DynamicSource k texts text}
    {f : Features} {p b e : Node} {mask : List Bool}

def Windows (shape : RawShape c k out xs) (source : DynamicSource k texts text)
    (marks : List Bool) : Prop :=
  Window c .FormalParameters k.parameterFlags (UTF16.stringToCodePoints source.joined)
    shape.params (shape.paramTail marks) ∧
  Window c k.bodyGoal k.bodyFlags (UTF16.stringToCodePoints source.bodyParse)
    shape.body (shape.bodyTail marks)

theorem operands_of_windows
    (d : Parse c k.expressionGoal [] out) (refined : FullyRefines c (root d) expr)
    (win : Windows (rawShape d) s mask)
    (params : RefinedText c .FormalParameters k.parameterFlags (UTF16.stringToCodePoints s.joined) p)
    (body : RefinedText c k.bodyGoal k.bodyFlags (UTF16.stringToCodePoints s.bodyParse) b) :
    operands (restoreSpans mask expr) = some (p,b) := by
  rw [rawRoot d] at refined
  obtain ⟨_,_,rp,rb,eq⟩ := (rawShape d).expression mask refined
  rw [eq,win.1.agree rfl rfl (rawShape d).parameter (.inl (rawShape d).rightWord) rp params,
    win.2.agree (by cases k <;> rfl) (by cases k <;> rfl) (rawShape d).code
      (.inr (rawShape d).closeWord) rb body]

end Ecma262.Runtime.DynamicEarlyAudit
