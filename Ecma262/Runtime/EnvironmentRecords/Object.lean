module

public import Ecma262.Runtime.EnvironmentRecords.Interface

@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- HasBinding on an Object Environment Record. Each effect carries its
own output heap into the next operation. Neither unscopables access
occurs on a miss or outside a with environment. -/
inductive ObjectSearch (δ : Dispatch) (r : Realm) (o : ObjectEnv) (n : JSString)
    (h : Heap) : Heap → Outcome Bool → Prop
  | absent (missing : Runs δ h (hasProperty o.object (.str n)) final (.ok false)) :
      ObjectSearch δ r o n h final (.ok false)
  | ordinary (found : Runs δ h (hasProperty o.object (.str n)) final (.ok true))
      (plain : o.isWith = false) : ObjectSearch δ r o n h final (.ok true)
  | nonObject (found : Runs δ h (hasProperty o.object (.str n)) mid (.ok true))
      (withEnv : o.isWith = true)
      (list : Runs δ mid (get o.object (.sym r.unscopablesSymbol)) final (.ok v))
      (primitive : ∀ x, v ≠ .object x) : ObjectSearch δ r o n h final (.ok true)
  | tested (found : Runs δ h (hasProperty o.object (.str n)) mid (.ok true))
      (withEnv : o.isWith = true)
      (list : Runs δ mid (get o.object (.sym r.unscopablesSymbol)) next (.ok (.object u)))
      (access : Runs δ next (get u (.str n)) final (.ok v)) :
      ObjectSearch δ r o n h final (.ok (!v.toBoolean r.options.web))
  | hasFailed (bad : Runs δ h (hasProperty o.object (.str n)) final (.error err)) :
      ObjectSearch δ r o n h final (.error err)
  | listFailed (found : Runs δ h (hasProperty o.object (.str n)) mid (.ok true))
      (withEnv : o.isWith = true)
      (bad : Runs δ mid (get o.object (.sym r.unscopablesSymbol)) final (.error err)) :
      ObjectSearch δ r o n h final (.error err)
  | accessFailed (found : Runs δ h (hasProperty o.object (.str n)) mid (.ok true))
      (withEnv : o.isWith = true)
      (list : Runs δ mid (get o.object (.sym r.unscopablesSymbol)) next (.ok (.object u)))
      (bad : Runs δ next (get u (.str n)) final (.error err)) :
      ObjectSearch δ r o n h final (.error err)

variable {h after : Heap} {δ : Dispatch} {r : Realm} {o : ObjectEnv} {n : JSString}

theorem object_search_iff :
    Runs δ h (objectHasBinding r o n) after out ↔ ObjectSearch δ r o n h after out := by
  unfold objectHasBinding
  constructor
  · intro run
    rcases Conventions.question_iff.mp run with ⟨mid,hit,first,rest⟩ | ⟨_,bad,rfl⟩
    · cases hit with
      | false => cases rest; exact .absent first
      | true =>
        cases isWith : o.isWith with
        | false =>
          simp only [isWith,Bool.false_eq_true,ite_false,ite_true] at rest
          cases rest
          exact .ordinary first isWith
        | true =>
          simp only [isWith,ite_true] at rest
          rcases Conventions.question_iff.mp rest with ⟨next,v,list,check⟩ | ⟨_,bad,rfl⟩
          · cases v
            case object u =>
              rcases Conventions.question_iff.mp check with ⟨last,b,access,tail⟩ | ⟨_,bad,rfl⟩
              · have result := ObjectSearch.tested first isWith list access
                cases sign : b.toBoolean r.options.web <;> rw [sign] at result tail <;>
                  cases tail <;> exact result
              · exact .accessFailed first isWith list bad
            all_goals cases check; exact .nonObject first isWith list (by intro x eq; cases eq)
          · exact .listFailed first isWith bad
    · exact .hasFailed bad
  · intro result
    cases result with
    | absent missing => exact missing.bind_normal .done
    | ordinary found plain => simp only [plain,Bool.false_eq_true,ite_false]; exact found.bind_normal .done
    | hasFailed bad => exact bad.bind_abrupt
    | listFailed found yes bad => simp only [yes,ite_true]; exact found.bind_normal bad.bind_abrupt
    | nonObject found yes list prim =>
      simp only [yes,ite_true]
      rename_i v
      cases v <;> first | exact found.bind_normal (list.bind_normal .done) | exact (prim _ rfl).elim
    | accessFailed found yes list bad =>
      simp only [yes,ite_true]
      exact found.bind_normal (list.bind_normal bad.bind_abrupt)
    | tested found yes list access =>
      simp only [yes,ite_true]
      refine found.bind_normal (list.bind_normal (access.bind_normal ?_))
      split <;> simp_all only [Bool.not_true,Bool.not_false,Bool.not_eq_true] <;> exact .done

theorem global_search_iff (g : GlobalEnv) :
    Runs δ h (hasBinding r (.global g) n) after out ↔
      if g.declarative.hasBinding n then after = h ∧ out = .ok true
      else ObjectSearch δ r g.object n h after out := by
  simp only [hasBinding,hasLexicalDeclaration]
  split <;> rename_i cond <;> simp only [cond,ite_true]
  · exact finish_iff
  · exact object_search_iff

theorem with_shadow (found : h.envs i = some (.object o))
    (present : Runs δ h (hasProperty o.object (.str n)) mid (.ok true))
    (yes : o.isWith = true)
    (list : Runs δ mid (get o.object (.sym r.unscopablesSymbol)) next (.ok (.object u)))
    (access : Runs δ next (get u (.str n)) last (.ok value))
    (blocked : value.toBoolean r.options.web = true)
    (outer : Runs δ last (getIdentifierReference r o.outer n strict) after out) :
    Runs δ h (getIdentifierReference r (some i) n strict) after out := by
  have test := ObjectSearch.tested present yes list access
  rw [blocked] at test
  exact identifier_iff.mpr (.outer found (object_search_iff.mpr test) (identifier_iff.mp outer))

end Ecma262.Runtime.EnvironmentRecords
