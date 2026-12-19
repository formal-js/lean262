module

public import Ecma262.Grammar.SourceCode
public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Await

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def fnWord := [102,117,110,99,116,105,111,110]
private def asyncWord := [97,115,121,110,99]

/-- Keyword tokens before the optional BindingIdentifier in each of the
four expression productions, including the no-LineTerminator condition. -/
inductive StartWords : DynamicKind → Stream → Prop where
  | ordinary (fn : t.text.map Fin.val = fnWord) : StartWords .normal [t]
  | generator (fn : t.text.map Fin.val = fnWord) (star : u.text.map Fin.val = [42]) :
      StartWords .generator [t,u]
  | asynchronous (a : x.text.map Fin.val = asyncWord) (line : t.lineBefore = false)
      (fn : t.text.map Fin.val = fnWord) : StartWords .asynchronous [x,t]
  | asyncGenerator (a : x.text.map Fin.val = asyncWord) (line : t.lineBefore = false)
      (fn : t.text.map Fin.val = fnWord) (star : u.text.map Fin.val = [42]) :
      StartWords .asyncGenerator [x,t,u]

def fragmentEnv (c : Config) (flags : List Argument) := bindArgs c (fun _ => false) flags

inductive StartNodes (c : Config) (k : DynamicKind) : List Node → Stream → Prop where
  | omitted (keys : StartWords k words) :
      StartNodes c k (words.map fun t => .terminal [t]) rest
  | named (keys : StartWords k words)
      (valid : Licensed c .BindingIdentifier (fragmentEnv c k.parameterFlags) ts rest inner) :
      StartNodes c k ((words.map fun t => .terminal [t]) ++
        [.production .BindingIdentifier ts (fragmentEnv c k.parameterFlags) inner]) rest

/-- The raw, pre-refinement operands. Both Licensed witnesses retain
the actual continuation, including the delimiters of the enclosing
function. The head contains everything before the left parenthesis. -/
structure RawShape (c : Config) (k : DynamicKind) (out : Stream) (xs : List Node) where
  head : List Node
  left : Token
  right : Token
  openBrace : Token
  closeBrace : Token
  params : Stream
  body : Stream
  pcs : List Node
  bcs : List Node
  start : StartNodes c k head (left :: (params ++ right :: openBrace :: (body ++ [closeBrace])))
  leftWord : left.text.map Fin.val = [40]
  rightWord : right.text.map Fin.val = [41]
  openWord : openBrace.text.map Fin.val = [123]
  closeWord : closeBrace.text.map Fin.val = [125]
  parameter : Licensed c .FormalParameters (fragmentEnv c k.parameterFlags) params
    (right :: openBrace :: (body ++ [closeBrace])) pcs
  code : Licensed c k.bodyGoal (fragmentEnv c k.bodyFlags) body [closeBrace] bcs
  streamEq : out = head.flatMap Node.span ++ left :: (params ++
    right :: openBrace :: (body ++ [closeBrace]))
  childrenEq : xs = head ++ [.terminal [left],
    .production .FormalParameters params (fragmentEnv c k.parameterFlags) pcs,
    .terminal [right],.terminal [openBrace],
    .production k.bodyGoal body (fragmentEnv c k.bodyFlags) bcs,.terminal [closeBrace]]

namespace RawShape

variable {c : Config} {k : DynamicKind} {out : Stream} {xs : List Node}
    (s : RawShape c k out xs)

def before := s.head ++ [Node.terminal [s.left]]
def middle := [Node.terminal [s.right],Node.terminal [s.openBrace]]
def after := [Node.terminal [s.closeBrace]]
def p := Node.production .FormalParameters s.params (fragmentEnv c k.parameterFlags) s.pcs
def b := Node.production k.bodyGoal s.body (fragmentEnv c k.bodyFlags) s.bcs

theorem shape : xs = s.before ++ (s.p :: (s.middle ++ (s.b :: s.after))) := by
  simpa only [before,p,middle,b,after,List.append_assoc,List.cons_append,List.nil_append]
    using s.childrenEq

theorem tokens : out = s.before.flatMap Node.span ++ (s.params ++
    (s.right :: s.openBrace :: (s.body ++ [s.closeBrace]))) := by
  simpa only [before,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Node.span,
    List.append_assoc,List.cons_append,List.nil_append] using s.streamEq

private theorem keys_filter (ts : Stream) :
    (ts.map fun t => Node.terminal [t]).filter (·.symbol.isSome) = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

private theorem head_limit {head : List Node} {rest : Stream}
    (start : StartNodes c k head rest) : (head.filter (·.symbol.isSome)).length ≤ 1 := by
  cases start with
  | omitted => rw [keys_filter]; decide
  | named => rw [List.filter_append,keys_filter]; exact Nat.le_refl 1

theorem small : (s.head.filter (·.symbol.isSome)).length ≤ 1 := head_limit s.start

theorem before_small : (s.before.filter (·.symbol.isSome)).length ≤ 1 := by
  simpa [before,Node.symbol] using s.small

theorem operands : xs.filter (·.symbol.isSome) =
    s.head.filter (·.symbol.isSome) ++ [s.p,s.b] := by
  conv => lhs; arg 2; rw [s.childrenEq]
  simp [Node.symbol,p,b]

end RawShape

private def ending (k : DynamicKind) : List Atom :=
  [.word [40],.call .FormalParameters k.parameterFlags,.word [41],.word [123],
   .call k.bodyGoal k.bodyFlags,.word [125]]

private def withName (k : DynamicKind) : List Atom :=
  .opt (.call .BindingIdentifier k.parameterFlags) :: ending k

variable {c : Config} {k : DynamicKind} {out : Stream}

private def atParen {head : List Node} (h : StartNodes c k head out)
    (d : Derivation c (productions c) (fun _ => false) (ending k) out []) :
    RawShape c k (head.flatMap Node.span ++ out) (head ++ d.forest) := by
  cases d with | word left d =>
    cases d with | call rp ep params cp d =>
      cases d with | word right d =>
        cases d with | word openBrace d =>
          cases d with | call rb eb body cb d =>
            cases d with | word closeBrace d =>
              cases d
              exact ⟨head,_,_,_,_,_,_,params.forest,body.forest,h,left,right,openBrace,closeBrace,
                ⟨_,rp,ep,cp,params,rfl⟩,⟨_,rb,eb,cb,body,rfl⟩,rfl,rfl⟩

theorem keyword_span (words : Stream) :
    (words.map fun t => Node.terminal [t]).flatMap Node.span = words := by
  induction words <;> simp [Node.span, *]

private def optionalName {words : Stream} (keys : StartWords k words)
    (d : Derivation c (productions c) (fun _ => false) (withName k) out []) :
    RawShape c k (words ++ out) ((words.map fun t => .terminal [t]) ++ d.forest) := by
  cases d with
  | skip d =>
    simpa only [keyword_span] using! atParen (.omitted keys) d
  | take d =>
    cases d with | call r enabled name check d =>
      have start := StartNodes.named keys ⟨_,r,enabled,check,name,rfl⟩
      simpa only [List.flatMap_append,keyword_span,List.flatMap_cons,List.flatMap_nil,
        Node.span,List.append_nil,List.append_assoc,List.singleton_append] using! atParen start d

private def decompose {r : Rule} (rule : r ∈ productions c k.expressionGoal)
    (sub : Derivation c (productions c) (fun _ => false) r.rhs out []) :
    RawShape c k out sub.forest := by
  cases k with
  | normal =>
    change _ ∈ rulesFunctionExpression at rule
    cases List.mem_singleton.mp rule
    cases sub with | word fn d => exact optionalName (.ordinary fn) d
  | generator =>
    change _ ∈ rulesGeneratorExpression at rule
    cases List.mem_singleton.mp rule
    cases sub with | word fn d => cases d with | word star d =>
      exact optionalName (.generator fn star) d
  | asynchronous =>
    change _ ∈ rulesAsyncFunctionExpression at rule
    cases List.mem_singleton.mp rule
    cases sub with | word a d => cases d with | noLT line d => cases d with | word fn d =>
      exact optionalName (.asynchronous a (by simpa [sameLine] using line) fn) d
  | asyncGenerator =>
    change _ ∈ rulesAsyncGeneratorExpression at rule
    cases List.mem_singleton.mp rule
    cases sub with | word a d => cases d with | noLT line d =>
      cases d with | word fn d => cases d with | word star d =>
        exact optionalName (.asyncGenerator a (by simpa [sameLine] using line) fn star) d

def rawShape (d : Parse c k.expressionGoal [] out) :
    RawShape c k out (root d).children := by
  cases d with
  | call rule _ sub _ tail =>
    cases tail
    exact decompose rule sub

theorem rawRoot (d : Parse c k.expressionGoal [] out) :
    root d = .production k.expressionGoal out (fun _ => false) (root d).children := by
  cases d with
  | call _ _ _ _ tail => cases tail; rfl

end Ecma262.Runtime.DynamicEarlyAudit
