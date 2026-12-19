module

public import Ecma262.Runtime.JSONStringProof.Recursion
public import Ecma262.Runtime.JSONStringProof.Quote

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSON.Effects
open Recursion Records

variable {δ : Dispatch} {r : Realm} {h h' : Heap} {s : SerializationRecord}
  {holder o : ObjectId} {k : JSString}

def applyToJSON (r : Realm) (k : JSString) (v : Value) : Program Value := do
  match v with
  | .object _ | .bigint _ =>
    let method ← getV r v (key "toJSON")
    if ← isCallable method then call method v [.string k] else return v
  | _ => return v

def applyReplacer (s : SerializationRecord) (k : JSString) (holder : ObjectId)
    (v : Value) : Program Value :=
  match s.replacer with
  | none => .done v
  | some f => call (.object f) (.object holder) [.string k,v]

theorem transformed_eq (r : Realm) (s : SerializationRecord) (k : JSString) (holder : ObjectId) :
    transformed r s k holder =
    Program.bind (get holder (.str k)) fun v =>
      Program.bind (applyToJSON r k v) (applyReplacer s k holder) := by
  apply congrArg (Program.bind (get holder (.str k)))
  funext v
  unfold applyReplacer
  cases v <;> simp only [applyToJSON,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  all_goals cases s.replacer <;> simp only [show @Pure.pure Program _ _ = @Program.done _ from rfl,
    Ecma262.Runtime.Program.bind_done] <;> try rfl
  all_goals
    apply congrArg (Program.bind _)
    funext method
    apply congrArg (Program.bind _)
    funext callable
    cases callable <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rfl

/-- If the getter, toJSON lookup or callback throws, all subsequent
calls are skipped. Otherwise their effects flow left to right. -/
theorem transformed_iff {out : Outcome Value} :
    Runs δ h (transformed r s k holder) h' out ↔
      (∃ e, Runs δ h (get holder (.str k)) h' (.error e) ∧ out = .error e) ∨
      ∃ mid v, Runs δ h (get holder (.str k)) mid (.ok v) ∧
        ((∃ e, Runs δ mid (applyToJSON r k v) h' (.error e) ∧ out = .error e) ∨
         ∃ after w, Runs δ mid (applyToJSON r k v) after (.ok w) ∧
           Runs δ after (applyReplacer s k holder w) h' out) := by
  rw [transformed_eq,Conventions.question_iff,or_comm]
  simp only [Conventions.question_iff,or_comm]

theorem push_iff {out : Outcome SerializationRecord} :
    Runs δ h (push s o) h' out ↔ h' = h ∧
      ((o ∈ s.stack ∧ out = .error (.fault .typeError)) ∨
       (o ∉ s.stack ∧ ∃ indent : JSString, indent.val = s.indent.val ++ s.gap.val ∧
        out = .ok {s with stack := o :: s.stack,indent})) := by
  by_cases active : o ∈ s.stack
  · simp only [push,List.contains_iff_mem,active,ite_true,not_true_eq_false,true_and,
      false_and,or_false]
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done
  · simp only [push,List.contains_iff_mem,active,ite_false,not_false_eq_true,true_and,false_and,
      false_or]
    constructor
    · intro run
      rcases Conventions.question_iff.mp run with ⟨_,_,build,rest⟩ | ⟨_,bad,_⟩
      · obtain ⟨rfl,_,eq⟩ := Quote.build_iff.mp build
        cases eq
        cases rest
        exact ⟨rfl,_,rfl,rfl⟩
      · obtain ⟨_,_,eq⟩ := Quote.build_iff.mp bad; contradiction
    · rintro ⟨rfl,indent,same,rfl⟩
      apply Runs.bind_normal (a := indent)
      · rw [Quote.build_iff,← same]; exact ⟨rfl,_,rfl⟩
      · exact .done

def Nested (s : SerializationRecord) (o : ObjectId) (inside : SerializationRecord) : Prop :=
  o ∉ s.stack ∧ inside.stack = o :: s.stack ∧ inside.indent.val = s.indent.val ++ s.gap.val ∧
  inside.gap = s.gap ∧ inside.replacer = s.replacer ∧ inside.propertyList = s.propertyList

theorem nested_iff {inside : SerializationRecord} :
    Runs δ h (push s o) h' (.ok inside) ↔ h' = h ∧ Nested s o inside := by
  rw [push_iff]
  constructor
  · rintro ⟨rfl,⟨_,eq⟩ | ⟨fresh,_,units,eq⟩⟩
    · contradiction
    · cases eq; exact ⟨rfl,fresh,rfl,units,rfl,rfl,rfl⟩
  · rintro ⟨rfl,fresh,stack,units,gap,replacer,names⟩
    refine ⟨rfl,.inr ⟨fresh,inside.indent,units,?_⟩⟩
    rw [← stack,← gap,← replacer,← names]

theorem Nested.no_cycles (inside : Nested s o inner) (prior : s.stack.Nodup) :
    inner.stack.Nodup := by
  rw [inside.2.1,List.nodup_cons]
  exact ⟨inside.1,prior⟩

theorem array_iff {f : Frame} :
    Runs δ h (enterArray r s o) h' (.ok f) ↔
      ∃ inner len, Nested s o inner ∧ Runs δ h (lengthOfArrayLike r o) h' (.ok len) ∧
        f = ⟨inner,o,s.indent,.array 0 len,[]⟩ := by
  constructor
  · intro run
    obtain ⟨_,_,pushRun,rest⟩ := bind_ok.mp run
    obtain ⟨rfl,nested⟩ := nested_iff.mp pushRun
    obtain ⟨_,_,len,done⟩ := bind_ok.mp rest
    cases done; exact ⟨_,_,nested,len,rfl⟩
  · rintro ⟨_,_,nested,len,rfl⟩
    exact .bind_normal (nested_iff.mpr ⟨rfl,nested⟩) (.bind_normal len .done)

def objectKeys (r : Realm) (s : SerializationRecord) (o : ObjectId) : Program (List JSString) :=
  match s.propertyList with
  | some names => .done names
  | none => ownNames r o

theorem object_eq (r : Realm) (s : SerializationRecord) (o : ObjectId) :
    enterObject r s o = (do
      let inner ← push s o
      let names ← objectKeys r s o
      return ⟨inner,o,s.indent,.object names,[]⟩) := by
  apply congrArg (Program.bind (push s o))
  funext inner
  unfold objectKeys
  cases s.propertyList with
  | some => rfl
  | none => exact (Program.bind_assoc _ _ _).symm

theorem object_iff {f : Frame} :
    Runs δ h (enterObject r s o) h' (.ok f) ↔
      ∃ inner names, Nested s o inner ∧
        (match s.propertyList with
        | some keys => h' = h ∧ names = keys
        | none => Runs δ h (enumerableOwnProperties r o .key) h' (.ok (names.map Value.string))) ∧
        f = ⟨inner,o,s.indent,.object names,[]⟩ := by
  have keys_iff (ks : List JSString) : Runs δ h (objectKeys r s o) h' (.ok ks) ↔
      (match s.propertyList with
      | some keys => h' = h ∧ ks = keys
      | none => Runs δ h (enumerableOwnProperties r o .key) h' (.ok (ks.map Value.string))) := by
    unfold objectKeys
    cases s.propertyList with
    | some =>
      constructor
      · intro run; cases run; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; exact .done
    | none => exact names_iff _
  rw [object_eq]
  constructor
  · intro run
    obtain ⟨_,_,pushRun,rest⟩ := bind_ok.mp run
    obtain ⟨rfl,nested⟩ := nested_iff.mp pushRun
    obtain ⟨_,_,keys,done⟩ := bind_ok.mp rest
    cases done; exact ⟨_,_,nested,(keys_iff _).mp keys,rfl⟩
  · rintro ⟨_,_,nested,keys,rfl⟩
    exact .bind_normal (nested_iff.mpr ⟨rfl,nested⟩) (.bind_normal ((keys_iff _).mpr keys) .done)


/-- An ancestor is an error only when the *transformed*, unboxed
value is a non-callable object that reaches the recursion check.
The IsArray query may still throw first, e.g. for a revoked proxy. -/
theorem cycle (converted : Runs δ h (transformed r s k holder) h₁ (.ok (.object o)))
    (cell : h₁.objects o = some c) (ordinary : c.isRawJSON = false)
    (unboxed : Runs δ h₁ (unbox r c (.object o)) h₂ (.ok (.object o)))
    (notFunction : Runs δ h₂ (isCallable (.object o)) h₃ (.ok false))
    (array : Runs δ h₃ (isArray (.object o)) h' (.ok kind)) (active : o ∈ s.stack) :
    Runs δ h (serializeJSONProperty r s k holder) h' (.error (.fault .typeError)) := by
  apply run_iff.mpr
  apply Recursion.Eval.error
  apply Runs.bind_abrupt (p := visitProperty r s k holder)
  apply Runs.bind_normal converted
  apply Runs.bind_normal (p := read o) (.step (.read cell) .done)
  dsimp only
  rw [ordinary]
  apply Runs.bind_normal unboxed
  apply Runs.bind_normal notFunction
  apply Runs.bind_normal array
  have bad : Runs δ h' (push s o) h' (.error (.fault .typeError)) :=
    push_iff.mpr ⟨rfl,.inl ⟨active,rfl⟩⟩
  cases kind
  · exact .bind_abrupt (p := enterObject r s o) (.bind_abrupt bad)
  · exact .bind_abrupt (p := enterArray r s o) (.bind_abrupt bad)

theorem getter_error (fail : Runs δ h (get holder (.str k)) h' (.error e)) :
    Runs δ h (serializeJSONProperty r s k holder) h' (.error e) := by
  have stop : Runs δ h (transformed r s k holder) h' (.error e) :=
    transformed_iff.mpr (.inl ⟨_,fail,rfl⟩)
  exact run_iff.mpr (.error (.bind_abrupt (p := visitProperty r s k holder) (.bind_abrupt stop)))

theorem replaced (got : Runs δ h (get holder (.str k)) h₁ (.ok v))
    (json : Runs δ h₁ (applyToJSON r k v) h₂ (.ok w))
    (replacer : s.replacer = some f)
    (changed : Runs δ h₂ (call (.object f) (.object holder) [.string k,w]) h' result) :
    Runs δ h (transformed r s k holder) h' result := by
  refine transformed_iff.mpr (.inr ⟨_,_,got,.inr ⟨_,_,json,?_⟩⟩)
  rwa [applyReplacer,replacer]

/-- For example, a replacer may suppress an active ancestor by
returning undefined. The resulting omission is handled by its caller. -/
theorem suppress (changed : Runs δ h (transformed r s k holder) h' (.ok .undefined)) :
    Runs δ h (serializeJSONProperty r s k holder) h' (.ok none) := by
  have visit : Runs δ h (visitProperty r s k holder) h' (.ok (.deliver none)) :=
    .bind_normal changed .done
  exact run_iff.mpr (.go (b := .deliver none) (.bind_normal visit .done) (.answer .done))

theorem append_preserves {f next : Frame}
    (run : Runs δ h (appendMember f k result) h' (.ok next)) :
    h' = h ∧ next.state = f.state ∧ next.owner = f.owner ∧
      next.remaining = f.remaining ∧ next.stepBack = f.stepBack := by
  unfold appendMember at run
  cases eq : f.remaining with
  | array => rw [eq] at run; cases run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | object =>
    rw [eq] at run
    cases result with
    | none => cases run; exact ⟨rfl,rfl,rfl,eq,rfl⟩
    | some text =>
      obtain ⟨_,_,name,rest⟩ := bind_ok.mp run
      obtain ⟨rfl,_⟩ := Quote.runs_iff.mp name
      obtain ⟨_,_,entry,done⟩ := bind_ok.mp rest
      obtain ⟨rfl,_⟩ := Quote.build_iff.mp entry
      cases done; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Restoration uses the pre-call stack. A child object fresh at
entry is eligible again at a sibling, so aliasing alone is not a cycle. -/
theorem sibling_fresh {f next : Frame} (entered : Nested f.state o inner)
    (run : Runs δ h (appendMember f k result) h' (.ok next)) :
    o ∈ inner.stack ∧ o ∉ next.state.stack ∧ next.state.indent = f.state.indent := by
  rw [(append_preserves run).2.1,entered.2.1]
  exact ⟨List.mem_cons_self,entered.1,rfl⟩

end Ecma262.Runtime.JSON.Effects
