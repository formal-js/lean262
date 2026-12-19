import Ecma262.Runtime.IteratorWindowAudit

namespace Checks.IteratorWindowAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords ArgumentAudit
open IteratorConstructors (helper Linked Installed)
open IteratorTransformAudit (publicCall)
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {args : List Value}
    {h first second third z : Heap} {obj o fn : ObjectId} {next a b c : Value}
    {err : Abrupt} {it : IteratorRecord}
local notation "dispatch" => ecmaDispatch caller opts host policy

local instance {α : Type} [DecidableEq α] : DecidableEq (Ecma262.Result α) := by
  intro x y
  cases x <;> cases y
  · exact decidable_of_iff _ ⟨congrArg Except.error, Except.error.inj⟩
  · exact .isFalse (by intro; contradiction)
  · exact .isFalse (by intro; contradiction)
  · exact decidable_of_iff _ ⟨congrArg Except.ok, Except.ok.inj⟩

theorem window_sizes :
    decideSize (.number (.ofInt (2^32-1))) = .ok (2^32-1) ∧
    decideSize (.number (.ofInt (2^32))) = .error .rangeError ∧
    decideSize (.number (.inf false)) = .error .typeError ∧
    decideSize (.number .negZero) = .error .rangeError ∧
    decideSize (.string (lit "3")) = .error .typeError ∧
    decideSize (.number (.finite false ⟨1022 * 2^52, by decide⟩)) = .error .typeError ∧
    undersized .undefined = .ok false ∧
    undersized (.string (lit "allow-partial")) = .ok true ∧
    undersized (.boolean true) = .error .typeError := by decide +kernel

theorem limits :
    count (.ofInt (2^53-1)) = some (.finite (2^53-1)) ∧
    count (.ofInt (2^53)) = none ∧ count .nan = none ∧
    count (.inf true) = none ∧ count (.inf false) = some .forever ∧
    count (.finite true ⟨1022 * 2^52, by decide⟩) = some (.finite 0) ∧
    count .negZero = some (.finite 0) ∧ count (.ofInt (-1)) = none := by decide +kernel

/-- Next need not be callable yet and no value is fetched by creation. -/
theorem installed_windows (live : Installed r h) (link : Linked r h Op.windows.member fn)
    (lookup : method dispatch obj (.get (key "next") (.object obj))
      (enter h r fn) first (.ok .undefined))
    (fresh : first.objects o = none) :
    Runs dispatch h (publicCall r Op.windows.member (.object obj)
      [.number .one,.string (lit "allow-partial")])
      {first.set o (helper r first (.lazy (.windows ⟨obj,.undefined,false⟩ 1 true [])))
        with contexts := h.contexts} (.ok (.object o)) := by
  apply (created live link).mpr
  have ok : check dispatch r .windows obj [.number .one,.string (lit "allow-partial")]
      (enter h r fn) (enter h r fn) (.ok (.windows 1 true)) := by
    simp only [check,followed_ok,ArrayFrom.guarded_ok,pure_ok]
    exact ⟨_,1,⟨rfl,by decide +kernel⟩,_,true,⟨rfl,by decide +kernel⟩,rfl,rfl⟩
  exact ⟨_,_,_,_,_,ok,checked ok,lookup,fresh,start_ready (checked ok),rfl,rfl,rfl⟩

theorem invalid_size_wins (fresh : h.objects o = none)
    (close : Runs δ (h.set o (errorCell (r.errorProto (.native .rangeError))))
      (ZipAudit.closing r (temporary obj)) z (.error err)) :
    Runs δ h (LazyFn.prepare r .windows (.object obj) [.number .zero,.null])
      z (.error (.thrown (.object o))) := by
  change run δ (LazyFn.prepare _ Op.windows.tag _ _) _ _ _
  rw [IteratorWindowAudit.run_prepare,prepare_error]
  left
  refine .inr ⟨_,?_,rfl⟩
  apply (invalid (fault := .rangeError) (by decide +kernel)).mpr
  exact ⟨_,_,fresh,close,rfl⟩

theorem conversion_throw_wins {reason : Value}
    (coerce : OperatorsAudit.coercion δ (toNumber r.options a) h first (.error (.thrown reason)))
    (close : Runs δ first (ZipAudit.closing r (temporary obj)) z (.error err)) :
    Runs δ h (LazyFn.prepare r .drop (.object obj) [a]) z (.error (.thrown reason)) := by
  change run δ (LazyFn.prepare _ Op.drop.tag _ _) _ _ _
  rw [IteratorWindowAudit.run_prepare,prepare_error]
  left
  refine .inr ⟨_,?_,rfl⟩
  rw [ArrayFrom.guarded_error]
  exact ⟨first,.thrown reason,first,.thrown reason,.inr ⟨_,coerce,rfl⟩,⟨rfl,rfl⟩,
    ArrayFrom.close_throw.mpr ⟨⟨_,close⟩,rfl⟩⟩

theorem fresh_chunk (arrays : TemplateAudit.Arrays δ)
    (one : stepValue δ r it h first (.ok (some a)))
    (two : stepValue δ r it first second (.ok (some b)))
    (arr : ObjectLists.array r [a,b] second z (.ok o)) :
    Runs δ h (lazyStep r (.chunks it 2)) z (.ok (some (.object o,.chunks it 2))) :=
  (initial (k := .chunks) arrays (by decide : 0 < 2)).mpr
    ⟨[a,b],_,.cons one (.cons two .nil),.inl ⟨rfl,.inl ⟨_,_,arr,rfl,rfl⟩⟩⟩

theorem abrupt_before_fill (arrays : TemplateAudit.Arrays δ)
    (one : stepValue δ r it h first (.ok (some a)))
    (two : stepValue δ r it first z (.error err)) :
    Runs δ h (lazyStep r (.windows it 3 true [])) z (.error err) :=
  (initial (k := .windows true) arrays (by decide : 0 < 3)).mpr
    ⟨[a],_,.cons one .nil,.inr ⟨by simp,.inr ⟨_,two,rfl⟩⟩⟩

theorem shift_one (arrays : TemplateAudit.Arrays δ)
    (got : stepValue δ r it h first (.ok (some c)))
    (arr : ObjectLists.array r [b,c] first z (.ok o)) :
    Runs δ h (lazyStep r (.windows it 2 true [a,b])) z
      (.ok (some (.object o,.windows it 2 true [b,c]))) := by
  change run δ _ _ _ _
  rw [slide (n := 2) (xs := [a,b]) arrays (by decide) rfl]
  exact .inl ⟨_,_,got,.inl ⟨_,_,arr,rfl,rfl⟩⟩

theorem no_second_close (arrays : TemplateAudit.Arrays δ)
    (one : stepValue δ r it h first (.ok (some a)))
    (done : stepValue δ r it first second (.ok none))
    (arr : ObjectLists.array r [a] second z (.ok o)) :
    Runs δ h (lazyStep r (.windows it 2 true [])) z (.ok (some (.object o,.lastPartial))) ∧
    Runs δ z (runHelperClosure r (.lazy .lastPartial) true) z (.ok none) := by
  have got : Runs δ h (lazyStep r (.windows it 2 true [])) z (.ok (some (.object o,.lastPartial))) :=
    (initial (k := .windows true) arrays (by decide : 0 < 2)).mpr
      ⟨[a],_,.cons one .nil,.inr ⟨by simp,.inl ⟨_,done,.inl ⟨_,_,arr,rfl,rfl⟩⟩⟩⟩
  exact ⟨got,(after_yield arrays (.windows (by decide) (by decide) (.inl rfl)) got).mpr
    (.inl ⟨rfl,rfl,rfl⟩)⟩

theorem reject_primitive_close
    (returned : Runs δ h (ZipAudit.closing r it) z (.ok (some (.boolean true)))) :
    Runs δ h (lazyStep r (.take it .zero)) z (.error (.fault .typeError)) := by
  change run δ _ _ _ _
  rw [←show Count.number (.finite 0) = .zero by decide +kernel,IteratorWindowAudit.run_take (q := .finite 0) (by exact (by decide : 0 < 2^53))]
  exact ⟨_,returned,rfl⟩

theorem infinite_no_value : ¬Runs δ h (lazyStep r (.drop it (.inf false))) z
    (.ok (some (a,state))) := by
  intro ran
  obtain ⟨_,_,_,⟨_,eq⟩|⟨_,_,eq⟩⟩ := forever.mp ran <;> cases eq

/-- take(1) leaves the iterator suspended after yielding the first
value. Only its following resumption closes it. -/
theorem deferred_close (ran : stepValue δ r it h first (.ok (some a)))
    (closed : Runs δ first (ZipAudit.closing r it) z (.ok none)) :
    Runs δ h (lazyStep r (.take it .one)) first (.ok (some (a,.take it .zero))) ∧
    Runs δ first (lazyStep r (.take it .zero)) z (.ok none) := by
  refine ⟨take_one ran,?_⟩
  change run δ _ _ _ _
  rw [←show Count.number (.finite 0) = .zero by decide +kernel,
    IteratorWindowAudit.run_take (q := .finite 0) (by exact (by decide : 0 < 2^53))]
  exact ⟨_,closed,rfl⟩

theorem skip_two (skip1 : stepObject δ r it h first (.ok (some obj)))
    (skip2 : stepObject δ r it first second (.ok (some obj)))
    (keep : stepValue δ r it second z (.ok (some a))) :
    Runs δ h (lazyStep r (.drop it (.ofInt 2))) z (.ok (some (a,.drop it .zero))) :=
  (drop_yield (n := 2) (by decide)).mpr
    ⟨rfl,_,.succ skip1 (.succ skip2 .zero),keep⟩

theorem only_full (arrays : TemplateAudit.Arrays δ)
    (one : stepValue δ r it h first (.ok (some a)))
    (done : stepValue δ r it first z (.ok none)) :
    Runs δ h (lazyStep r (.windows it 2 false [])) z (.ok none) :=
  (initial (k := .windows false) arrays (by decide : 0 < 2)).mpr
    ⟨[a],_,.cons one .nil,.inr ⟨by simp,.inl ⟨_,done,rfl,rfl⟩⟩⟩

end Checks.IteratorWindowAudit
