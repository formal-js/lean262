module

public import Ecma262.Runtime.ExpressionCoverage.Assignment.Grammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Calls
open Grammar ASI SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def kinds := [NT.CallExpression,.SuperCall,.ImportCall]

def childKinds := [NT.MemberExpression,.CallExpression,.SuperCall,.ImportCall,
  .AssignmentExpression,.Expression]

def levels := NT.CallMemberExpression :: kinds

/-- The supplemental CallMemberExpression replaces the whole cover.
Its operands are the MemberExpression and Arguments of that parse. -/
inductive Form (c : Config) : NT → List Node → Prop
  | cover (p : Retained c .CallMemberExpression q) :
      Form c .CallExpression [q]
  | head (f : Retained c .MemberExpression callee) (a : Retained c .Arguments args) :
      Form c .CallMemberExpression [callee,args]
  | special (tag : nt = .SuperCall ∨ nt = .ImportCall)
      (p : Retained c nt (.production nt t e ns)) : Form c .CallExpression [.production nt t e ns]
  | recursive (f : Retained c .CallExpression callee)
      (a : Retained c .Arguments (.production .Arguments t e ns)) :
      Form c .CallExpression [callee,.production .Arguments t e ns]
  | indexed (f : Retained c .CallExpression callee) (lb : spelling l = [91])
      (key : Retained c .Expression (.production .Expression t e ns)) (rb : spelling r = [93]) :
      Form c .CallExpression [callee,.terminal l,.production .Expression t e ns,.terminal r]
  | dotted (f : Retained c .CallExpression callee) (dot : spelling d = [46])
      (name : nt = .IdentifierName ∨ nt = .PrivateIdentifier) :
      Form c .CallExpression [callee,.terminal d,.token nt token sub]
  | tagged (f : Retained c .CallExpression callee)
      (literal : Retained c .TemplateLiteral (.production .TemplateLiteral t e ns))
      (on : e .Tagged = true) :
      Form c .CallExpression [callee,.production .TemplateLiteral t e ns]
  | super (w : spelling kw = [115,117,112,101,114]) (a : Retained c .Arguments args) :
      Form c .SuperCall [.terminal kw,args]
  | one (spec : Retained c .AssignmentExpression x) :
      Form c .ImportCall [.terminal kw,.terminal l,x,.terminal r]
  | oneComma (spec : Retained c .AssignmentExpression x) :
      Form c .ImportCall [.terminal kw,.terminal l,x,.terminal sep,.terminal r]
  | two (spec : Retained c .AssignmentExpression x) (opts : Retained c .AssignmentExpression y) :
      Form c .ImportCall [.terminal kw,.terminal l,x,.terminal sep,y,.terminal r]
  | twoComma (spec : Retained c .AssignmentExpression x) (opts : Retained c .AssignmentExpression y) :
      Form c .ImportCall [.terminal kw,.terminal l,x,.terminal sep,y,.terminal last,.terminal r]

variable {c : Config} {ctx : Context} {x y : Node} {k : NT} {ts : Stream} {ρ : Env} {xs : List Node}

theorem call_row (m : row ∈ rows c .CallExpression) (h : Row c row xs)
    (tags : xs.map tag = row.map (symbol c ρ))
    (complete : fullyRefined (.production .CallExpression ts ρ xs) = true) :
    Form c .CallExpression xs := by
  change row ∈ [_,_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases h; rename_i first rest; cases rest
  · change false = true at complete; contradiction
  · exact .special (.inl rfl) first
  · exact .special (.inr rfl) first
  · rename_i a t
    cases t
    exact .recursive first a
  · rename_i l t
    cases t with
    | call key t =>
      cases t with
      | word r t => cases t; exact .indexed first l key r
  · rename_i dot t
    cases t with | token t => cases t; exact .dotted first dot (.inl rfl)
  · rename_i literal t
    cases t
    refine .tagged first literal ?_
    simp only [List.cons_append,List.nil_append,List.map_cons,List.cons.injEq] at tags
    have same := tags.2.1
    simp only [tag,symbol,Tag.call.injEq,true_and] at same
    rw [same]
    rfl
  · rename_i dot t
    cases t with | token t => cases t; exact .dotted first dot (.inr rfl)

theorem import_row (m : row ∈ rows c .ImportCall) (h : Row c row xs) :
    Form c .ImportCall xs := by
  change row ∈ [_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  all_goals
    cases h; rename_i t
    cases t; rename_i t
    cases t; rename_i spec t
    cases t; rename_i t
    cases t
  · exact .one spec
  · rename_i t; cases t; exact .oneComma spec
  · rename_i opts t; cases t; rename_i t; cases t; exact .two spec opts
  · rename_i opts t; cases t; rename_i t; cases t; rename_i t; cases t; exact .twoComma spec opts

theorem ordinary (m : k ∈ levels) (member : row ∈ rows c k) (h : Row c row xs)
    (tags : xs.map tag = row.map (symbol c ρ))
    (complete : fullyRefined (.production k ts ρ xs) = true) : Form c k xs := by
  simp only [levels,kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · cases List.mem_singleton.mp member
    cases h with
    | call f t => cases t with | call a t => cases t; exact .head f a
  · exact call_row member h tags complete
  · cases List.mem_singleton.mp member
    cases h with
    | word w t => cases t with | call a t => cases t; exact .super w a
  · exact import_row member h

theorem grammar (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels) :
    Form ctx.grammar k xs := by
  have gen := p.generated
  generalize eq : Node.production k ts ρ xs = x at gen
  cases gen with
  | make license step mask =>
    have syn : LexicalAudit.syntactic k := by
      simp only [levels,kinds,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨row,member,h⟩ := layout syn license
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ordinary m member (StatementAudit.Bindings.project h (StatementAudit.unchanged _) mask)
        (StatementAudit.preserve_children h (StatementAudit.unchanged _) mask).1 p.valid.complete
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ordinary m member (StatementAudit.Bindings.project h below mask)
        (StatementAudit.preserve_children h below mask).1 p.valid.complete
    | callMember _ _ d sub =>
      cases eq
      have parsed := (Assignment.before_parse d).retained sub mask
      exact .cover parsed
    | assignment _ _ context =>
      simp only [levels,kinds,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

end Ecma262.Runtime.ExpressionCoverage.Calls
