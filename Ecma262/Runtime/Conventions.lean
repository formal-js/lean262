module

public import Ecma262.Runtime.Statement
public import Ecma262.Grammar.SourceCode

@[expose] public section

namespace Ecma262.Runtime.Conventions

/- Algorithm steps, positional arguments, and aliases. An alias introduced
by a continuation is in scope only in that continuation. Its value may
itself be a reference to mutable data. -/
structure Parameters (α : Type) (required optional : Nat) where
  positional : Fin required → α
  bracketed : Fin optional → Option α
  rest : List α

def parameters (args : List α) (required optional : Nat) (enough : required ≤ args.length) :
    Parameters α required optional where
  positional i := args[i.val]'(Nat.lt_of_lt_of_le i.isLt enough)
  bracketed i := args[required + i.val]?
  rest := args.drop (required + optional)

/-- A mutable specification List or Record has an identity. A shallow
copy duplicates its immediate contents and preserves every nested identity.
This store is for specification data, separate from ECMAScript objects. -/
structure Store (α : Type) where
  contents : Nat → Option α

def Store.put (s : Store α) (i : Nat) (x : α) : Store α :=
  ⟨fun j => if j = i then some x else s.contents j⟩

def Store.shallowCopy (s : Store α) (fromId newId : Nat) (t : Store α) : Prop :=
  s.contents newId = none ∧ ∃ x, s.contents fromId = some x ∧ t = s.put newId x

theorem Store.separate {s t : Store α} (copy : s.shallowCopy i j t) (y : α) :
    (t.put i y).contents j = s.contents i ∧ (t.put j y).contents i = s.contents i := by
  obtain ⟨fresh,x,found,rfl⟩ := copy
  have ne : i ≠ j := fun eq => by rw [eq,fresh] at found; cases found
  simp [put,ne,Ne.symm ne,found]

variable {δ : Dispatch} {h h' : Heap} {p : Program α} {k : α → Program β}

/-- The continuation always receives exactly the result of the previous
steps. In the abrupt case the enclosing algorithm returns immediately. -/
def continueWith (k : α → Program β) : Outcome α → Program β
  | .ok x => k x
  | .error err => .fail err

theorem steps_iff {out : Outcome β} : Runs δ h (Program.bind p k) h' out ↔
    ∃ mid answer, Runs δ h p mid answer ∧ Runs δ mid (continueWith k answer) h' out := by
  constructor
  · intro run
    induction p generalizing h with
    | endWith answer => exact ⟨h,answer,.done,by cases answer <;> exact run⟩
    | step cmd next ih =>
      cases run with
      | step effect rest =>
        obtain ⟨mid,answer,head,tail⟩ := ih _ rest
        exact ⟨mid,answer,.step effect head,tail⟩
    | saveGenerator g ctx task next _ ih =>
      cases run with
      | saveGenerator fresh rest =>
        obtain ⟨mid,answer,head,tail⟩ := ih _ rest
        exact ⟨mid,answer,.saveGenerator fresh head,tail⟩
    | startAsync ctx cap task next _ ih =>
      cases run with
      | startAsync start rest =>
        obtain ⟨mid,answer,head,tail⟩ := ih _ rest
        exact ⟨mid,answer,.startAsync start head,tail⟩
    | loop state body next _ ih =>
      cases run with
      | loop steps rest =>
        obtain ⟨mid,answer,head,tail⟩ := ih _ rest
        exact ⟨mid,answer,.loop steps head,tail⟩
  · rintro ⟨mid,answer,head,tail⟩
    cases answer with
    | ok x => exact head.bind_normal tail
    | error err => cases tail; exact head.bind_abrupt

theorem question_iff {out : Outcome β} : Runs δ h (Program.bind p k) h' out ↔
    (∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) h' out) ∨
    (∃ err, Runs δ h p h' (.error err) ∧ out = .error err) := by
  constructor
  · intro run
    obtain ⟨mid,answer,head,tail⟩ := steps_iff.mp run
    cases answer with
    | ok x => exact .inl ⟨mid,x,head,tail⟩
    | error err => cases tail; exact .inr ⟨err,head,rfl⟩
  · rintro (⟨_,_,head,tail⟩ | ⟨_,head,rfl⟩)
    · exact head.bind_normal tail
    · exact head.bind_abrupt

/-- The ! annotation requires a proof about the preceding algorithm.
Assertions and notes have no run-time effect. -/
def AlwaysNormal (δ : Dispatch) (h : Heap) (p : Program α) : Prop :=
  ∀ final err, ¬Runs δ h p final (.error err)

theorem bang_iff (safe : AlwaysNormal δ h p) {out : Outcome β} :
    Runs δ h (Program.bind p k) h' out ↔
      ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) h' out := by
  rw [question_iff]
  exact or_iff_left (fun ⟨e,run,_⟩ => safe _ e run)

/-- Expanding an inline ? into an explicit materialized completion and
a case split is an equality of programs, even in suspended computations. -/
theorem expand_question (p : Program α) (k : α → Program β) :
    Program.bind p.capture (continueWith k) = Program.bind p k := by
  induction p with
  | endWith answer => cases answer <;> rfl
  | _ => simp only [Program.bind,Program.capture, *]

theorem repeat_iff {body : σ → Program (σ ⊕ α)} :
    Runs δ h (Program.repeatFrom state body) h' out ↔ Repeats δ h state body h' out := by
  constructor
  · intro run
    cases run with
    | loop steps rest => cases rest; exact steps
  · exact fun steps => .loop steps .done

theorem method_iff {m : Method α} :
    Runs δ h (invoke o m) h' out ↔
    ∃ cell body, h.objects o = some cell ∧ δ.body h.contexts o cell m = some body ∧
      Runs δ h body h' out := by
  constructor
  · intro run
    cases run with
    | step step rest =>
      cases rest
      cases step with
      | invoke found chosen body => exact ⟨_,_,found,chosen,body⟩
  · rintro ⟨_,_,found,chosen,body⟩
    exact .step (.invoke found chosen body) .done

/-- The arguments are effectful expressions. The callback receives
their values only once both evaluations have finished normally. -/
def apply₂ (op : α → β → Program γ) (a : Program α) (b : Program β) : Program γ :=
  Program.bind a fun x => Program.bind b (op x)

theorem apply₂_normal {op : α → β → Program γ} {a : Program α} {b : Program β} :
    Runs δ h (apply₂ op a b) h' (.ok z) ↔
      ∃ h₁ x h₂ y, Runs δ h a h₁ (.ok x) ∧ Runs δ h₁ b h₂ (.ok y) ∧
        Runs δ h₂ (op x y) h' (.ok z) := by
  simp only [apply₂,question_iff,reduceCtorEq,and_false,
    exists_false,or_false]
  constructor
  · rintro ⟨h₁,x,left,h₂,y,right,body⟩
    exact ⟨h₁,x,h₂,y,left,right,body⟩
  · rintro ⟨h₁,x,h₂,y,left,right,body⟩
    exact ⟨h₁,x,left,h₂,y,right,body⟩

/-- A(B(), C.[[D]]) + E(F()) with each subexpression and the final
operator allowed to affect the heap or complete abruptly. -/
theorem evaluation_order (a : α → β → Program γ) (b : Program α) (cd : Program β)
    (e : ε → Program ζ) (f : Program ε) (add : γ → ζ → Program η) :
    apply₂ add (apply₂ a b cd) (Program.bind f e) =
    (do
      let tmp1 ← b
      let tmp2 ← cd
      let tmp3 ← a tmp1 tmp2
      let tmp4 ← f
      let tmp5 ← e tmp4
      let tmp6 ← add tmp3 tmp5
      return tmp6) := by
  simp only [apply₂,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    Program.bind_assoc]

theorem binary_expression (r : Realm) (lhs : Evaluation) (op : BinaryOp) (rhs : Evaluation) :
    binaryExpression r lhs op rhs =
      apply₂ (fun x y => binaryResult r x op y) (evalValue r lhs) (evalValue r rhs) := rfl

/-- An if with a following else evaluates the predicate only once.
Informative text and invariants do not occur among executable commands. -/
def branch (test : Program Bool) (yes no : Program α) : Program α :=
  Program.bind test fun b => if b then yes else no

/-- State is the tuple of aliases updated by substeps. Returning inr
returns from the algorithm immediately, including from a nested loop. -/
def forEach (body : σ → α → Program (σ ⊕ β)) (after : σ → Program β) :
    List α → σ → Program β
  | [], s => after s
  | x :: xs, s => Program.bind (body s x) fun
    | .inl s' => forEach body after xs s'
    | .inr y => .done y

theorem forEach_return {body : σ → α → Program (σ ⊕ β)}
    (step : Runs δ h (body s x) h' (.ok (.inr y))) :
    Runs δ h (forEach body after (x :: xs) s) h' (.ok y) := by
  rw [forEach]
  exact step.bind_normal .done

/-- For abstract operations with a non-completion result domain α
(such as a List or Record), Program.done denotes the implicit normal
return. The statement-language return forms below separately distinguish
the explicitly marked Completion Records. -/
theorem implicit_normal (value : α) :
    Runs δ h (.done value) h' out ↔ h' = h ∧ out = .ok value := by
  constructor
  · intro run; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

/-- Completion is specifically the identity operation on Completion
Records. A plain return cannot take a Completion Record as its operand.
The other constructors describe the explicit return notations. -/
def completion (c : Completion) : Completion := c

inductive ReturnForm where
  | plain (v : Option Value)
  | viaCompletion (c : Completion)
  | normalCompletion (v : Option Value)
  | throwCompletion (v : Value)
  | returnCompletion (v : Value)
  | record (c : Completion)

def ReturnForm.meaning : ReturnForm → Completion
  | .plain v | .normalCompletion v => .normal v
  | .viaCompletion c => completion c
  | .throwCompletion v => .throw v
  | .returnCompletion v => .returnValue v
  | .record c => c

/-- In statement algorithms a normal completion may be empty. Break,
continue, return and throw all propagate unchanged, including targets. -/
def question (c : Completion) (rest : Option Value → Statement) : Statement :=
  match c with
  | .normal v => rest v
  | _ => .done (completion c)

def bang (c : Completion) (_ : ∃ v, c = .normal v) : Option Value := c.value

theorem question_abrupt (c : Completion) (abrupt : ¬ ∃ v, c = .normal v)
    (rest : Option Value → Statement) :
    question c rest = .done c := by
  cases c with
  | normal v => exact False.elim (abrupt ⟨v,rfl⟩)
  | _ => rfl

theorem question_normal (c : Completion) (normal : ∃ v, c = .normal v)
    (rest : Option Value → Statement) :
    question c rest = rest (bang c normal) := by
  obtain ⟨_,rfl⟩ := normal
  rfl

theorem return_question (c : Completion) :
    question c (fun v => .done (ReturnForm.plain v).meaning) =
      .done (ReturnForm.viaCompletion c).meaning := by cases c <;> rfl

theorem completed_record (r : Realm) (run : Runs δ h stmt h' (.ok c)) :
    Runs δ h (completed r stmt) h' (.ok (completion c)) := by
  apply Runs.bind_normal run.capture
  exact .done

theorem completed_throw (r : Realm) (run : Runs δ h stmt h' (.error (.thrown v))) :
    Runs δ h (completed r stmt) h' (.ok (ReturnForm.throwCompletion v).meaning) := by
  apply Runs.bind_normal run.capture
  exact .done

theorem completed_fault (r : Realm) (run : Runs δ h stmt h' (.error (.fault kind)))
    (fresh : h'.objects obj = none) :
    Runs δ h (completed r stmt) (h'.set obj (errorCell (r.errorProto (.native kind))))
      (.ok (.throw (.object obj))) := by
  apply Runs.bind_normal run.capture
  exact .step (.alloc fresh) .done

theorem completed_return (r : Realm) (run : Runs δ h stmt h' (.error (.returned v))) :
    Runs δ h (completed r stmt) h' (.ok (ReturnForm.returnCompletion v).meaning) := by
  apply Runs.bind_normal run.capture
  exact .done

/-- The capture tuple is fixed when the closure is created. If a captured
value is an identity, the body can still observe subsequent mutations. -/
structure AbstractClosure (Captures Args : Type) (Result : Type u) where
  captures : Captures
  body : Captures → Args → Result

def AbstractClosure.call {Result : Type u} (c : AbstractClosure Captures Args Result) (args : Args) : Result :=
  c.body c.captures args

def permitted : Completion → Prop
  | .normal _ | .throw _ => True
  | .returnValue _ | .breakLoop .. | .continueLoop .. => False

/-- Every possible return of a completion-valued Abstract Closure at
this call must be normal or throw. Violations are not silently replaced
with throws or other permitted results. -/
def AbstractClosure.ValidAt (c : AbstractClosure Captures Args Statement)
    (r : Realm) (δ : Dispatch) (h : Heap) (args : Args) : Prop :=
  ∀ final out, Runs δ h (completed r (c.call args)) final out →
    ∃ record, out = .ok record ∧ permitted record

theorem AbstractClosure.excludes_return (c : AbstractClosure Captures Args Statement)
    (valid : c.ValidAt r δ h args) :
    ¬Runs δ h (c.call args) h' (.ok (.returnValue v)) := by
  intro run
  obtain ⟨record,eq,allowed⟩ := valid _ _ (completed_record r run)
  cases eq
  exact allowed

open Grammar

/-- An explicit algorithm can itself be a function of additional
parameters, including one returning a Program. 'missing' is different
from an explicit definition with no answer on the given input. -/
inductive Definition (α : Type u) where
  | explicit (algorithm : α)
  | missing
  | disabled

abbrev Association (α : Type u) :=
  NT → Node → List (Node × Option α) → Definition α

def nonterminal : Node → Bool
  | .production .. => true
  | .terminal _ | .token .. => false

/-- Both ordinary and named terminals are ignored when counting the
nonterminals in the syntactic grammar. The lexical tree under a named
terminal is available separately for explicitly specified operations. -/
def dispatch {α : Type u} (rules : Association α) (node : Node) (answers : List (Option α)) : Option α :=
  match node with
  | .production nt _ _ children =>
    let below := children.zip answers
    match rules nt node below with
    | .explicit algorithm => some algorithm
    | .disabled => none
    | .missing =>
      match below.filter (fun p => nonterminal p.1) with
      | [(_,inherited)] => inherited
      | _ => none
  | _ => none

def syntaxDirected {α : Type u} (rules : Association α) (node : Node) : Option α :=
  node.fold (dispatch rules)

def matchedText (node : Node) : Source := sourceText node.span

def associations {α : Type u} (rules : Association α) (children : List Node) :=
  children.map (fun child => (child,syntaxDirected rules child))

theorem zip_answers {α : Type u} (rules : Association α) (children : List Node) :
    children.zip (Node.foldChildren (dispatch rules) children) =
      associations rules children := by
  induction children with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zip_cons_cons, Node.foldChildren, ih]
    rfl

theorem only_nonterminals {α : Type u} (rules : Association α) (children : List Node) :
    (associations rules children).filter (fun p => nonterminal p.1) =
    associations rules (children.filter nonterminal) := by
  induction children with
  | nil => rfl
  | cons x xs ih =>
    unfold associations at *
    cases h : nonterminal x <;> simp only [List.map_cons, List.filter_cons,h,ih] <;> simp

/-- A chain production returns the entire operation, so the parameter
tuple and the resulting computation are unchanged. -/
theorem chain {α : Type u} (rules : Association α) (nt : NT) (span : Stream) (params : Env)
    (children : List Node)
    (missing : rules nt (.production nt span params children)
      (associations rules children) = .missing)
    (sole : children.filter nonterminal = [child]) :
    syntaxDirected rules (.production nt span params children) =
      syntaxDirected rules child := by
  rw [syntaxDirected,Node.fold,dispatch]
  simp only [zip_answers, missing, only_nonterminals, sole]
  rfl

/-- A source-level SDO may execute only after static validation of the
same parsed tree, including all supplemental parses and regexp checks.
Additional site-specific early errors can further restrict this relation. -/
inductive Evaluate {Args α : Type} (entry : SourceCode.Entry) (features : SourceCode.Features)
    (source : Source) (rules : Association (Args → Program α)) (args : Args) (δ : Dispatch) :
    Node → Heap → Heap → Outcome α → Prop where
  | run {h h' : Heap} (accepted : SourceCode.Accepted entry features source tree)
      (selected : syntaxDirected rules tree = some op)
      (effects : Runs δ h (op args) h' out) :
      Evaluate entry features source rules args δ tree h h' out

theorem static_first (run : Evaluate entry features source rules args δ tree h h' out) :
    SourceCode.check entry features tree = .ok () := by
  cases run with
  | run accepted _ _ => exact accepted.errors

theorem bind_ok_split {δ : Dispatch} {h h' : Heap} {α β : Type} {p : Program α}
    {k : α → Program β} {y : β} (run : Runs δ h (p.bind k) h' (.ok y)) :
    ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) h' (.ok y) := by
  rcases question_iff.mp run with done | ⟨_,_,eq⟩
  · exact done
  · contradiction

theorem bind_ok_iff {δ : Dispatch} {h f : Heap} {α β : Type} {p : Program α}
    {k : α → Program β} {z : β} :
    Runs δ h (p.bind k) f (.ok z) ↔ ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) f (.ok z) :=
  ⟨bind_ok_split,fun ⟨_,_,one,two⟩ => Runs.bind_normal one two⟩

end Ecma262.Runtime.Conventions
