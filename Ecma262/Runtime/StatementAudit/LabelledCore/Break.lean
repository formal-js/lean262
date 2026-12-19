module

public import Ecma262.Runtime.StatementAudit.Hoistable.Core
public import Ecma262.Runtime.StatementAudit.BlocksCore

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Labelled
open Grammar ScriptSyntax SourceCode LabelAudit LoopAudit Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {c cfg : Config} {n x y z tree idNode body : Node}
    {s : Site} {path start : List Nat} {k j : NT} {ts us vs a b : Grammar.Stream}
    {ρ σ τ : Env} {xs ys : List Node} {src : Source}

/-- A name contributed by an enclosing label of the current chain. -/
def InChain (root : Node) (start : List Nat) (name : JSString) : Prop :=
  ∃ x path idNode body, Route root start x path ∧ LabelAudit.Layout .statement x idNode body ∧
    identifierStringValue idNode = some name

def Reached (n : Node) (s : Site) (x : Node) : Prop :=
  ∃ sc, Reach .breaks {} n sc x ∧ ∀ name ∈ sc.active, InChain s.tree s.path name

theorem through (ok : Accepted .script (sourceFeatures r opts) src n)
    (here : Reached n s tree) (steps : Route s.tree s.path tree path)
    (layout : LabelAudit.Layout .statement tree idNode (.production .Statement ts ρ [x]))
    : Reached n s x := by
  obtain ⟨sc,h,labels⟩ := here
  obtain ⟨pos,loc⟩ := reach_occurrence h
  obtain ⟨name,value⟩ := label_name ok (occurrence_child loc layout.positions.1) layout.positions.2.1
  have inside : ∀ nm ∈ (sc.enter name).active, InChain s.tree s.path nm := by
    intro nm mem
    rcases List.mem_append.mp mem with m|m
    · exact labels _ m
    · cases List.mem_singleton.mp m
      exact ⟨_,_,_,_,steps,layout,value⟩
  cases layout
  have item := Reach.step h (inner := sc.enter name) (by
    simp [LabelAudit.route,Node.symbol,Node.children,Labels.badLabel,value]) (.tail _ (.tail _ (.head _)))
  have child := Reach.step item (inner := sc.enter name) rfl (.head _)
  have next := Reach.step child (inner := if x.symbol == some .BlockStatement then
      (sc.enter name).clear else sc.enter name)
    (by simp [LabelAudit.route,Node.symbol,Node.children,LabelAudit.Kind.goal]) (List.Mem.head _)
  refine ⟨_,next,?_⟩
  split <;> exact inside

theorem reached (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement) (steps : Route s.tree s.path tree path) :
    Reached n s tree := by
  induction steps with
  | first =>
    obtain ⟨_,_,_,_,_,_,rfl,d,focus⟩ := req.direct
    exact ⟨{},d.to_leaf focus (by decide) req.tag .breaks,by simp⟩
  | next steps layout _ ih =>
    exact through ok ih steps layout

theorem Reached.break_target (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement)
    (known : Reached n s (.production .BreakStatement us σ
      [.terminal a,.production .LabelIdentifier vs τ xs,.terminal b]))
    (value : identifierStringValue (.production .LabelIdentifier vs τ xs) = some name) :
    InChain s.tree s.path name := by
  obtain ⟨sc,h,labels⟩ := known
  have clean : LabelAudit.Clean (config r (base r) n) n := by
    obtain ⟨_,_,_,_,_,_,rfl,_,_⟩ := req.direct
    exact (clean_iff _ _).mp (labels_checked ok)
  exact labels _ (clean.breakTarget h rfl rfl value)


theorem break_target (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement) (steps : Route s.tree s.path tree path)
    (layout : LabelAudit.Layout .statement tree idNode (.production .Statement ts ρ
      [.production .BreakStatement us σ [.terminal a,.production .LabelIdentifier vs τ xs,.terminal b]]))
    (value : identifierStringValue (.production .LabelIdentifier vs τ xs) = some name) :
    InChain s.tree s.path name :=
  (through ok (reached ok req steps) steps layout).break_target ok req value

theorem break_compile (name : JSString)
    (read : LabelAudit.decode cfg (.production .LabelIdentifier vs τ xs) = .ok name) :
    compile r opts (.production .BreakStatement us σ
        [.terminal a,.production .LabelIdentifier vs τ xs,.terminal b]) path cfg false =
      .ok (.body {code := .break (some name)}) := by
  have id : compile r opts (.production .LabelIdentifier vs τ xs) (1::path) cfg false =
      .ok (.name name) := by
    rw [LabelAudit.identifier _ rfl]
    unfold LabelAudit.decode at read
    split at read <;> try contradiction
    rename_i allowed
    rw [ite_eq_left allowed]
    cases decoded : identifierStringValue (.production .LabelIdentifier vs τ xs) <;>
      rw [decoded] at read <;> cases read <;> rfl
  have parts : pieces r opts .BreakStatement [.terminal a,.production .LabelIdentifier vs τ xs,
      .terminal b] path cfg false =
      .ok [.word (spelling a),.name name,.word (spelling b)] := by
    unfold compile at id
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil]
    erw [id]; rfl
  conv =>
    lhs; whnf; arg 2
    change pieces r opts .BreakStatement [.terminal a,.production .LabelIdentifier vs τ xs,
      .terminal b] path cfg false
    rw [parts]
  rfl

theorem jump_name (ok : Accepted .script (sourceFeatures r opts) src n)
    (loc : Visit n path (.production .BreakStatement us σ
      [.terminal a,.production .LabelIdentifier vs τ xs,.terminal b])) :
    ∃ name, identifierStringValue (.production .LabelIdentifier vs τ xs) = some name ∧
      LabelAudit.decode (config r (base r) n) (.production .LabelIdentifier vs τ xs) = .ok name := by
  apply label_value ok (path := 1::path)
  refine ⟨by rw [List.reverse_cons]; exact occurrence_child loc.found rfl,?_⟩
  intro outer rest
  rw [List.reverse_cons,List.append_assoc,loc.inherited]
  cases outer <;> rfl

theorem compile_target (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement) (steps : Route s.tree s.path tree path)
    (layout : LabelAudit.Layout .statement tree idNode (.production .Statement ts ρ
      [.production .BreakStatement us σ [.terminal a,.production .LabelIdentifier vs τ xs,.terminal b]]))
    (edge : Edge (base r) .Statement ρ .BreakStatement σ)
    (loc : Visit n (0::2::path) (.production .Statement ts ρ
      [.production .BreakStatement us σ [.terminal a,.production .LabelIdentifier vs τ xs,.terminal b]])) :
    ∃ name, InChain s.tree s.path name ∧
      compile r opts (.production .Statement ts ρ
        [.production .BreakStatement us σ [.terminal a,.production .LabelIdentifier vs τ xs,.terminal b]])
        (0::2::path) (config r (base r) n) false = .ok (.body {code := .break (some name)}) := by
  let jump := Node.production .BreakStatement us σ
    [.terminal a,.production .LabelIdentifier vs τ xs,.terminal b]
  have focus : Focus (base r) .Statement (.production .Statement ts ρ [jump]) (0::2::path) false
      ⟨jump,0::0::2::path,false⟩ := .next (by decide) edge (.leaf (by decide))
  have visit : Visit n (0::0::2::path) jump :=
    ⟨focus.found loc.found,focus.inherit_mode loc.inherited⟩
  obtain ⟨name,value,read⟩ := jump_name ok visit
  exact ⟨name,break_target ok req steps layout value,(focus.compile_eq _ _ _).trans (break_compile _ read)⟩

end Ecma262.Runtime.StatementAudit.Labelled
