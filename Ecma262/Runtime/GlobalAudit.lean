module

public import Ecma262.Runtime.GlobalAudit.Operations

@[expose] public section

namespace Ecma262.Runtime.GlobalAudit
open ReferenceRecords

variable {δ : Dispatch} {h m : Heap} {g : GlobalEnv} {env : EnvId}
    {b : LexicalName} {ls : List LexicalName} {ds : List VarScoped} {sites : Sites}

/-- The first lexical declaration can prevent all further checks and
initializers. This includes its own interaction with an exotic global. -/
theorem first {err : Abrupt} (stop : Runs δ h (checkLexical env b) m (.error err)) :
    Runs δ h (globalDeclarationInstantiation env (b :: ls) ds sites) m (.error err) := by
  rw [exact_program, failure_iff]
  exact ⟨[], checkLexical env b, _, h, rfl,.nil,stop⟩

theorem already_bound (found : h.envs env = some (.global g))
    (bound : hasLexicalDeclaration g b.name = true) :
    Runs δ h (globalDeclarationInstantiation env (b :: ls) ds sites) h
      (.error (.fault .syntaxError)) := by
  apply first
  refine .step (.readEnv found) ?_
  simp only [Program.bind,Program.done,Bind.bind,pure,bound,ite_true]
  exact .done

theorem restricted_name (found : h.envs env = some (.global g))
    (absent : hasLexicalDeclaration g b.name = false) {d : Property}
    (call : method δ g.object.object (.own (.str b.name)) h m (.ok (some d)))
    (locked : d.configurable = false) :
    Runs δ h (globalDeclarationInstantiation env (b :: ls) ds sites) m
      (.error (.fault .syntaxError)) := by
  obtain ⟨cell,body,existsCell,chosen,work⟩ := call
  apply first
  refine .step (.readEnv found) ?_
  simp only [Program.bind,Program.done,Bind.bind,pure,absent,Bool.false_eq_true,ite_false]
  refine .step (.invoke existsCell chosen work) ?_
  simp only [Program.bind,Program.done,pure,locked,Bool.not_false,ite_true]
  exact .done

/-- A throwing [[GetOwnProperty]] trap preserves both the value that was
thrown and the heap after the trap. No SyntaxError replaces it. -/
theorem trap (found : h.envs env = some (.global g))
    (absent : hasLexicalDeclaration g b.name = false)
    (call : method δ g.object.object (.own (.str b.name)) h m (.error err)) :
    Runs δ h (globalDeclarationInstantiation env (b :: ls) ds sites) m (.error err) := by
  obtain ⟨cell,body,existsCell,chosen,work⟩ := call
  apply first
  refine .step (.readEnv found) ?_
  simp only [Program.bind,Program.done,Bind.bind,pure,absent,Bool.false_eq_true,ite_false]
  exact .step (.invoke existsCell chosen work) .done

def entered (h : Heap) (r : Realm) (id : Nat) : Heap :=
  {h with contexts := scriptContext r id :: h.contexts}

theorem declaration_fault {fault : Fault} {r : Realm} {id : Nat} {s : BodyCode} {o : ObjectId}
    (bad : Runs δ (entered h r id)
      (globalDeclarationInstantiation r.globalEnv s.lexical s.variables s.legacySites)
      m (.error (.fault fault))) (fresh : m.objects o = none) :
    Runs δ h (scriptEvaluation r id s)
      {m.set o (errorCell (r.errorProto (.native fault))) with contexts := h.contexts}
      (.ok (.throw (.object o))) := by
  exact declaration_failure bad (.inl ⟨_,o,⟨o,fresh,rfl,rfl⟩,rfl,rfl⟩)

theorem trap_thrown {r : Realm} {id : Nat} {s : BodyCode} {v : Value}
    (bindings : s.lexical = b :: ls)
    (found : h.envs r.globalEnv = some (.global g))
    (absent : hasLexicalDeclaration g b.name = false)
    (call : method δ g.object.object (.own (.str b.name)) (entered h r id) m (.error (.thrown v))) :
    Runs δ h (scriptEvaluation r id s) {m with contexts := h.contexts}
      (.ok (.throw v)) := by
  apply declaration_failure (m := m) (err := .thrown v)
  · rw [bindings]
    exact trap found absent call
  · exact ⟨rfl,rfl⟩

end Ecma262.Runtime.GlobalAudit
