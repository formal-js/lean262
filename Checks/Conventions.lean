import Ecma262.Runtime.Conventions

namespace Checks.Conventions
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.Conventions

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {δ : Dispatch} {h h' : Heap} (r : Realm)

theorem args_absence :
    let a := parameters [Value.null] 1 1 (by decide)
    let b := parameters [Value.null,.undefined,.boolean true,.null] 1 1 (by decide)
    a.positional 0 = .null ∧ a.bracketed 0 = none ∧ a.rest = [] ∧
    b.bracketed 0 = some .undefined ∧ b.rest = [.boolean true,.null] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem copy_preserves_references (o : ObjectId) :
    let s : Store (List ObjectId) := ⟨fun _ => none⟩
    let before := s.put 1 [o]
    let after := before.put 2 [o]
    before.shallowCopy 1 2 after ∧ (after.put 1 []).contents 2 = some [o] :=
  ⟨⟨rfl,_,rfl,rfl⟩,rfl⟩

theorem read_after_write (live : h.objects o = some old) (new : Cell) :
    Runs δ h (apply₂ (fun _ x => .done x) (write o new) (read o)) (h.set o new) (.ok new) :=
  .step (.write live) (.step (.read (Heap.get_set ..)) .done)

theorem first_throw_retains_effect (live : h.objects o = some old) (new : Cell)
    (later : Program β) (combine : α → β → Program γ) (value : Value) :
    let first : Program α := do write o new; .fail (.thrown value)
    Runs δ h (apply₂ combine first later) (h.set o new) (.error (.thrown value)) :=
  .step (.write live) .done

theorem branch_only_once (old : h.objects o = some before) (after : Cell) (v : Value) :
    Runs δ h (branch (do write o after; return false) (.raise .typeError) (.done v))
      (h.set o after) (.ok v) := .step (.write old) .done

theorem reject_bang (v : Value) :
    ¬AlwaysNormal δ h (Program.fail (α := Value) (.thrown v)) :=
  fun ok => ok _ _ .done

theorem iterate :
    let body := fun (n x : Nat) =>
      if x = 0 then Program.done (Sum.inr n) else .done (.inl (n + x))
    Conventions.forEach body (fun _ => .raise .typeError) [2,4,0,9] 1 = .done 7 := rfl

theorem ordinary_true :
    let c := Completion.normal (some (.boolean true))
    (ReturnForm.plain (some (.boolean true))).meaning = c ∧
    (ReturnForm.normalCompletion (some (.boolean true))).meaning = c ∧
    (ReturnForm.record c).meaning = c ∧ (ReturnForm.viaCompletion c).meaning = c :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem targets_preserved (v : Option Value) (label : JSString) (k : Option Value → Statement) :
    question (.breakLoop v (some label)) k = .done (.breakLoop v (some label)) ∧
    question (.continueLoop v (some label)) k = .done (.continueLoop v (some label)) :=
  ⟨rfl,rfl⟩

theorem throw_object (fresh : h.objects o = none) :
    Runs δ h (completed r (.raise .typeError))
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.ok (.throw (.object o))) :=
  completed_fault r .done fresh

theorem capture_addend :
    let addend := 41
    let closure : AbstractClosure Nat Nat Nat := ⟨addend,fun a x => x + a⟩
    closure.call 1 = 42 := rfl

theorem capture_identity (live : h.objects o = some old) (new : Cell) :
    let closure : AbstractClosure ObjectId Unit (Program Cell) := ⟨o,fun id _ => read id⟩
    Runs δ h (do write o new; closure.call ()) (h.set o new) (.ok new) :=
  .step (.write live) (.step (.read (Heap.get_set ..)) .done)

theorem closure_no_return (v : Value) :
    let c : AbstractClosure Value Unit Statement := ⟨v,fun val _ => .done (.returnValue val)⟩
    ¬c.ValidAt r δ h () := by
  intro c valid
  exact c.excludes_return (h' := h) (v := v) valid .done

theorem closure_can_throw (v : Value) :
    let c : AbstractClosure Value Unit Statement := ⟨v,fun val _ => .fail (.thrown val)⟩
    c.ValidAt r δ h () := by
  intro c final out run
  cases run
  exact ⟨.throw v,rfl,trivial⟩

def left : Token := ⟨[123],false,[32]⟩
def semi : Token := ⟨[59],false,[32]⟩
def right : Token := ⟨[125],true,[10]⟩

def block : Parse {} .Block [] [left,semi,right] := by
  refine Derivation.call (part := [left,semi,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl .done
  refine Derivation.call (part := [semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := [semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact Derivation.call (part := [semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl .done) rfl .done

theorem trivia : matchedText (root block) = [123,32,59,10,125] := rfl

/-- Hypothetical missing Block rule from the draft's SDO example.
The real Block Evaluation rule is explicit and creates a scope. -/
def implicitBlock : Association (Value → Statement) := fun nt _ _ =>
  match nt with
  | .EmptyStatement => .explicit fun v => .done (.normal (some v))
  | _ => .missing

theorem block_shape : ∃ e₁ e₂ e₃ e₄ e₅, root block =
    .production .Block [left,semi,right] e₁
      [.terminal [left], .production .StatementList [semi] e₂
        [.production .StatementListItem [semi] e₃ [.production .Statement [semi] e₄
          [.production .EmptyStatement [semi] e₅ [.terminal [semi]]]]],.terminal [right]] :=
  ⟨_,_,_,_,_,rfl⟩

theorem chain_has_parameter (v : Value) :
    (syntaxDirected implicitBlock (root block)).map (· v) = some (.done (.normal (some v))) := by
  obtain ⟨_,_,_,_,_,shape⟩ := block_shape
  rw [shape]
  simp [syntaxDirected,Node.fold,Node.foldChildren,implicitBlock,dispatch,nonterminal]

theorem override (explicitBlock : Value → Statement) :
    let rules := fun nt n below =>
      if nt = NT.Block then Definition.explicit explicitBlock else implicitBlock nt n below
    syntaxDirected rules (root block) = some explicitBlock := rfl

theorem no_chain (t : Token) (kids : List Node) :
    let namedTerminal := Node.token .IdentifierName t kids
    let nt := Node.production .Statement [] (fun _ => false) []
    nonterminal namedTerminal = false ∧
    syntaxDirected implicitBlock (.production .StatementList [] (fun _ => false) [nt,nt]) = none :=
  ⟨rfl,rfl⟩

def emptyScript : Parse {} .Script [] [] := by
  refine Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def evaluateEmpty : Association (Unit → Statement) := fun nt _ children =>
  match nt,children with
  | .Script,[] => .explicit fun _ => .done (.normal (some .undefined))
  | _,_ => .missing

theorem empty_evaluation :
    Evaluate .script {} [] evaluateEmpty () δ (root emptyScript) h h (.ok (.normal (some .undefined))) := by
  refine .run ?_ rfl .done
  exact ⟨.parsed (.eof (.inl rfl)) emptyScript .finish ⟨.unchanged,rfl⟩,
    rfl,rfl,fun _ mem => by cases mem⟩

theorem invalid_excluded (bad : SourceCode.check entry features tree = .error .syntaxError) :
    ¬Evaluate entry features source rules args δ tree h h' out := by
  intro run
  rw [static_first run] at bad
  cases bad

end Checks.Conventions
