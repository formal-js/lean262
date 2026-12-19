module

public import Ecma262.Runtime.SourceAgreement.Localization.Declaration

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Prefixes
open Grammar Layouts Categories

def changes : List (List Nat) := [[43,43],[45,45]]
def unaryWords : List (List Nat) :=
  [[100,101,108,101,116,101],[118,111,105,100],[116,121,112,101,111,102],[43],[45],[126],[33]]
def waiting : List Nat := [97,119,97,105,116]

def avoid (back enabled : Bool) : List (List Nat) :=
  if back then changes else
  changes ++ unaryWords ++ if enabled then [waiting] else []

def core : List NT :=
  [.IdentifierReference,.PrimaryExpression,.MemberExpression,.NewExpression,
   .CoverCallExpressionAndAsyncArrowHead,.CallExpression,.OptionalExpression,.LeftHandSideExpression]

def others : List NT :=
  [.Literal,.ArrayLiteral,.ObjectLiteral,.FunctionExpression,.ClassExpression,.GeneratorExpression,
   .AsyncFunctionExpression,.AsyncGeneratorExpression,.TemplateLiteral,
   .SubstitutionTemplate,.CoverParenthesizedExpressionAndArrowParameterList,
   .SuperProperty,.MetaProperty,.NewTarget,.ImportMeta,.Arguments,
   .SuperCall,.ImportCall,.OptionalChain]

def units (back : Bool) : List NT := core ++ others ++ if back then [.ClassTail,.TemplateSpans] else []

def allowed (back enabled : Bool) (w : List Nat) :=
  !(avoid back enabled).contains w

def check (back : Bool) (parent : NT) : List Atom → Bool
  | .word w :: _ => allowed back true w
  | .token nt _ :: _ =>
    (avoid back true).all fun w => !(possibilities nt).contains (kind w)
  | .call nt args :: _ => (units back).contains nt &&
    (back || !core.contains nt || (core.contains parent && args == Holes.args))
  | _ => false

set_option maxRecDepth 8192
set_option smartUnfolding false

private theorem checked (c : Config) (back : Bool) :
    (units back).all (fun nt => LexicalAudit.syntactic nt && (nt == .IdentifierReference ||
      (rows c nt).all fun row => check back nt (orient back row))) = true := by
  cases back <;> rfl


def Boundary (back enabled : Bool) (ts : Stream) :=
  ∃ word tail, orient back (text ts) = word :: tail ∧ word ∉ avoid back enabled

private theorem weaken (back enabled : Bool) :
    ∀ {w}, w ∈ avoid back enabled → w ∈ avoid back true := by
  cases back <;> cases enabled <;> intro w h
  · exact List.mem_append_left _ h
  all_goals exact h

private theorem one (back : Bool) (t : Token) :
    orient back (text [t]) = [t.text.map Fin.val] := by cases back <;> rfl

private theorem reference (p : Licensed c .IdentifierReference env ts rest xs)
    (valid : enabled = true → env .Await = true) (back : Bool) :
    Boundary back enabled ts := by
  obtain ⟨r,m,e,_,d,rfl⟩ := p
  change _ ∈ rulesIdentifierReference at m
  simp only [rulesIdentifierReference,List.mem_cons,List.not_mem_nil,or_false] at m
  generalize ht : ts ++ rest = both at d
  rcases m with rfl|rfl|rfl
  · cases d with
    | call mm en sub ok end' =>
      cases end'
      obtain rfl := List.append_cancel_right ht
      obtain ⟨t,rfl,k⟩ := identifier ⟨_,mm,en,ok,sub,rfl⟩
      refine ⟨_,_,one _ t,?_⟩
      intro bad
      have no : Categories.Kind.ordinary ∉ (avoid back enabled).map kind := by
        cases back <;> cases enabled <;> decide +kernel
      exact no (k ▸ List.mem_map_of_mem (f := kind) bad)
  · cases d with
    | word word end' =>
      cases end'
      obtain rfl := List.append_cancel_right (show ts ++ rest = [_] ++ rest from ht)
      refine ⟨_,_,one _ _,?_⟩
      rw [word]
      cases back <;> cases enabled <;> decide
  · have off := e .Await false (.head _)
    cases enabled with
    | true => exact Bool.noConfusion ((valid rfl).symm.trans off)
    | false =>
      cases d with
      | word word end' =>
        cases end'
        obtain rfl := List.append_cancel_right (show ts ++ rest = [_] ++ rest from ht)
        refine ⟨_,_,one _ _,?_⟩
        rw [word]
        cases back <;> decide




private theorem follow (p : Licensed c nt env ts rest xs) (m : nt ∈ units back)
    (active : back = false → enabled = true → core.contains nt = true → env .Await = true) :
    Boundary back enabled ts := by
  by_cases ident : nt = .IdentifierReference
  · subst nt
    cases back
    · exact reference p (fun e => active rfl e rfl) false
    · exact reference p (enabled := false) (by simp) true
  obtain ⟨syn,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked c back) _ m)
  have all := (Bool.or_eq_true_iff.mp ok).resolve_left (fun h => ident (beq_iff_eq.mp h))
  obtain ⟨row,mem,f⟩ := layout syn p
  have valid := List.all_eq_true.mp all _ mem
  have h := f.oriented back
  have start := (flatten_orient back xs).trans (congrArg (orient back ∘ text) p.span)
  have each : ∀ x ∈ orient back xs, x ∈ xs := by
    cases back <;> simp [orient]
  generalize orient back row = slots at h valid
  generalize orient back xs = ys at h start each
  unfold Boundary
  simp only [Function.comp_apply] at start
  rw [←start]
  cases h with
  | done => contradiction
  | word t _ =>
    rw [flatten,List.flatMap_cons,Node.span,one]
    exact ⟨_,_,rfl,fun l => Bool.noConfusion (((Bool.not_eq_true' _).mp valid).symm.trans
      (List.contains_iff_mem.mpr (weaken back enabled l)))⟩
  | @token _ _ child t sub _ =>
    have atNode := each _ (.head _)
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp atNode
    cases p.children syn a _ b e with
    | token cat parsed =>
      rw [flatten,List.flatMap_cons,Node.span,one]
      exact ⟨_,_,rfl,fun l => Bool.noConfusion (((Bool.not_eq_true' _).mp
        (List.all_eq_true.mp valid _ (weaken back enabled l))).symm.trans
          (List.contains_iff_mem.mpr (Categories.member cat parsed)))⟩
  | @call child args part _ sub _ _ _ lic _ =>
    have atNode := each _ (.head _)
    obtain ⟨member,propagate⟩ := Bool.and_eq_true_iff.mp valid
    have next : back = false → enabled = true → core.contains child = true →
        bindArgs c env args .Await = true := by
      intro last on coreChild
      simp only [last,coreChild,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at propagate
      obtain ⟨parent,rfl⟩ := propagate
      exact active last on parent
    obtain ⟨word,tail,e,k⟩ := follow lic (List.contains_iff_mem.mp member) next
    rw [flatten,List.flatMap_cons,Node.span,e]
    exact ⟨_,_,rfl,k⟩
termination_by sizeOf xs
decreasing_by
  have small := List.sizeOf_lt_of_mem atNode
  simp only [Node.production.sizeOf_spec] at small
  omega



theorem lhs (p : Licensed c .LeftHandSideExpression env ts rest xs) (back : Bool) :
    Boundary back (env .Await) ts :=
  follow p (by cases back <;> decide) (fun _ e _ => e)

end Ecma262.Runtime.SourceAgreement.Localization.Prefixes
