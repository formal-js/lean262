module

public import Ecma262.Runtime.LegacyAudit
public import Ecma262.Runtime.StatementAudit.Items
public import Ecma262.Runtime.SuperAudit
public import Ecma262.Runtime.SourceRejection

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar SourceCode ScriptSyntax

variable {r : Realm} {opts : Options} {src : Source} {n x : Node} {parts : List ScriptBody}
    {ts us : Grammar.Stream} {ρ σ : Env}

def base (r : Realm) : Config := {annexB := r.browser}

def localSupport (r : Realm) (opts : Options) (n : Node) : Prop :=
  ∀ ts us ρ σ x, n = tree ts us ρ σ x →
    Each r opts (config r (base r) n) (base r) x [0,0]

theorem finish_web (ok : Accepted .script (sourceFeatures r opts) src n) (s : ScriptBody) :
    ∃ result, withLegacySites (config r (base r) n) opts n [] s = .ok result := by
  obtain ⟨sites,compiled⟩ := LegacyAudit.forCode ok
  unfold withLegacySites
  split
  · exact ⟨_,rfl⟩
  · simp [config,base,sourceFeatures] at compiled ⊢
    rw [compiled]
    exact ⟨_,rfl⟩

theorem valid (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : closed parts) (names : (ScriptBody.list parts).namesValid = true) :
    invalid n (ScriptBody.list parts) = false := by
  obtain ⟨a,b,d,e⟩ := SuperAudit.script ok
  obtain ⟨br,ct,usingDecl⟩ := ready.flags
  simp [invalid,br,ct,usingDecl,names,containsOutsideFunction,a,b,d,e]

/-- The Script translation obligation reduces to the direct items.
All script-level checks, including the Annex B processing of function
declarations, follow from source acceptance and these local hypotheses. -/
theorem translation (ok : Accepted .script (sourceFeatures r opts) src n)
    (itemsOk : localSupport r opts n) :
    ∃ s, translatedScript r opts (base r) n = .ok s := by
  have parsed : ASI.RefinedText (base r) .Script [] src n := ok.parsed
  rcases from_text parsed r opts with ⟨_,empty⟩|⟨ts,us,ρ,σ,x,sites,rfl,order,actual⟩
  · exact ⟨_,empty⟩
  have each := itemsOk _ _ _ _ _ rfl
  obtain ⟨bs,compiled,matched,closed⟩ := order.assemble each rfl
  have legal := valid ok closed (matched.valid order ok)
  have labels : validLabelsFor (config r (base r) (tree ts us ρ σ x)) (tree ts us ρ σ x) = true :=
    labels_checked ok
  rw [actual]
  simp only [finishScript,content,no_using ok order.kind,labels,Bool.false_eq_true,ite_false,
    ite_true,top,compiled,Except.map,Bind.bind,Except.bind,legal]
  exact finish_web ok _

theorem stored {h : Heap} {id : Nat} (ok : Accepted .script (sourceFeatures r opts) src n)
    (itemsOk : localSupport r opts n)
    (free : h.scripts id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ h', Runs δ h (parseScript r (.points src) host opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨r,n,host⟩ := by
  obtain ⟨_,compiled⟩ := translation ok itemsOk
  exact SourceRejection.scriptStored ok compiled free

end Ecma262.Runtime.StatementAudit
