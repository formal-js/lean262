module

public import Ecma262.Runtime.JSONAgreement.Prefix

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAgreement
open Grammar SourceAgreement.Localization Supplemental

/-- A JSON value consumed as one assignment expression, including its
precise stopping point on a larger input and the fully refined tree. -/
structure ValueAt (ts rest : Stream) : Prop where
  stops : Stops .AssignmentExpression (ts ++ rest) rest
  unique : Determined .AssignmentExpression inner ts rest

namespace Prefix

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {ts rest : Stream} {nt childNT : NT} {env : Env} {args : List Argument}

theorem At.stops (h : At k (ts ++ rest) rest) (known : tracked.contains nt) :
    Stops nt (ts ++ rest) rest := by
  rintro _ _ _ _ ⟨r,row,_,_,d,_⟩ here
  exact (sound h d (List.all_eq_true.mp (List.all_eq_true.mp (check k) _
    (List.contains_iff_mem.mp known)) _ row) here).2

def sole (k : Kind) (nt : NT) := (productions {} nt).filter fun r => !accepts k false r.rhs

theorem At.row {r : Rule} (h : At k (ts ++ rest) rest) (m : r ∈ productions {} nt)
    (d : Derivation {} (productions {}) env r.rhs (ts ++ rest) rest) :
    r ∈ sole k nt := by
  refine List.mem_filter.mpr ⟨m,?_⟩
  cases fit : accepts k false r.rhs
  · rfl
  · exact Bool.noConfusion (sound h d fit rfl).1

theorem At.transfer (h : At k (ts ++ rest) rest)
    (route : sole k nt = [⟨[],[.call childNT args],.always⟩])
    (plain : ∀ kids,
      request (.production nt ts env [.production childNT ts (bindArgs {} env args) kids]) = none)
    (det : Determined childNT (bindArgs {} env args) ts rest) :
    Determined nt env ts rest := by
  have direct : Direct nt env childNT (bindArgs {} env args) ts rest := by
    rintro xs ⟨r,row,_,_,d,rfl⟩
    have only := h.row row d
    rw [route,List.mem_singleton] at only
    subst r
    exact singleCall d
  exact direct.transfer plain det

theorem At.value (h : At k (ts ++ rest) rest)
    (det : Determined .UnaryExpression clear ts rest) : ValueAt ts rest := by
  refine ⟨h.stops rfl,?_⟩
  have shared (nt : NT) (ok : upper.contains nt) :
      sole k nt = sole .atom nt ∨ nt = .UnaryExpression := by
    simp only [upper,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | right; rfl | left; cases k <;> rfl
  iterate 14
    refine h.transfer ((shared _ rfl).resolve_right (by intro bad; cases bad) |>.trans rfl)
      (fun _ => rfl) ?_
  exact (show ∀ e, e = clear → Determined _ e ts rest from fun e eq => eq.symm ▸ det) _ (by funext p;cases p <;> rfl)

theorem At.unary (h : At k (ts ++ rest) rest) (positive : k ≠ .negative)
    (det : Determined .PrimaryExpression clear ts rest) :
    Determined .UnaryExpression clear ts rest := by
  have shared (nt : NT) (ok : (.UnaryExpression :: lower).contains nt) (ne : nt ≠ .PrimaryExpression) :
      sole k nt = sole .atom nt := by
    simp only [lower,List.mem_cons,List.contains_iff_mem,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> cases k <;> first | rfl | contradiction
  iterate 5
    refine h.transfer ((shared _ rfl (by intro bad; cases bad)).trans rfl) (fun _ => rfl) ?_
  exact (show ∀ e, e = clear → Determined _ e ts rest from fun e eq => eq.symm ▸ det) _ (by funext p;cases p <;> rfl)

end Prefix

variable {ts : Stream} {rp : Token}

private def expressionRule : List Atom → Bool
  | [.call .AssignmentExpression _] | [.call .Expression _,.word [44],.call .AssignmentExpression _] => true
  | _ => false

/-- Expression allows comma, AssignmentExpression does not. In the
supplemental parse the next token is the final closing parenthesis, so
no comma continuation can follow the first assignment. -/
private theorem expression_end (value : ValueAt ts [rp]) (right : rp.text.map Fin.val = [41])
    (d : Derivation {} (productions {}) env body src final)
    (fit : expressionRule body) (atStart : src = ts ++ [rp]) : final = [rp] := by
  induction d with
  | @call nt r _ args part mid tail _ row enabled sub check next ih _ =>
    change expressionRule (.call nt args :: tail) = true at fit
    unfold expressionRule at fit
    split at fit <;> try contradiction
    all_goals rename_i form; cases form
    · cases next
      exact value.stops ⟨_,row,enabled,check,sub,rfl⟩ atStart
    · have rules : (productions {} .Expression).all (fun r => expressionRule r.rhs) := rfl
      have here := ih (List.all_eq_true.mp rules _ row) atStart
      cases next with
      | word eq _ =>
        cases here
        rw [right] at eq
        contradiction
  | _ => contradiction

theorem ValueAt.expression (value : ValueAt ts [rp]) (right : rp.text.map Fin.val = [41]) :
    Determined .Expression inner ts [rp] := by
  have route : Direct .Expression inner .AssignmentExpression inner ts [rp] := by
    rintro xs ⟨r,row,_,_,d,rfl⟩
    change r ∈ rulesExpression at row
    simp only [rulesExpression,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl|rfl
    · have e : bindArgs {} inner [.pass .In,.pass .Yield,.pass .Await] = inner := by
        funext p; cases p <;> rfl
      simpa only [e] using singleCall d
    · generalize eq : ts ++ [rp] = source at d
      cases d with
      | call mem _ sub _ next =>
        have rules : (productions {} .Expression).all (fun r => expressionRule r.rhs) := rfl
        have here := expression_end value right sub (List.all_eq_true.mp rules _ mem) eq.symm
        cases next with
        | word spell _ =>
          cases here
          rw [right] at spell
          contradiction
  exact route.transfer (fun _ => rfl) value.unique

end Ecma262.Runtime.JSONAgreement
