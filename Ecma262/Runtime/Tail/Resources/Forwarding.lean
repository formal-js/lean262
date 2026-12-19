module

public import Ecma262.Runtime.Tail.Resources.ForwardingLoop

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open WeakConstructors (active enter wrap)
open Effects (Target Mode pushed push PublishedResult)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {a b : Site} {more : List Site} {x : Target} {h f : Heap} {δ : Dispatch}
  {c : Cell} {out : Outcome Value} {mode : Mode} {xs ys : ContextStack}
  {opts : ScriptSyntax.Options} {initial : Realm} {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch initial opts host policy

theorem logical_frames (xs : ContextStack) (sites : List Site) :
    frames .growing xs sites = sites.reverse.map Site.frame ++ xs := by
  induction sites generalizing xs with
  | nil => rfl
  | cons a more ih =>
    simp only [frames,Mode.keep,id_eq,ih,List.reverse_cons,List.map_append,List.map_singleton,
      List.append_assoc,List.singleton_append]

private theorem shorter (same : inheritedFrame ys = inheritedFrame xs) (a : Site) (more : List Site) :
    frames .bounded ys (a :: more) = compressed (frames .growing xs (a :: more)) := by
  induction more generalizing a xs ys with
  | nil => exact congrArg (List.cons a.frame) same
  | cons b more ih =>
    apply ih
    simp only [Mode.keep,id_eq,compressed,Site.frame,active,inheritedFrame,Option.isSome_none,
      Bool.false_eq_true,ite_false,Ecma262.Runtime.Tail.Resources.Effects.Route.compact_again,same]

theorem compressed_frames (xs : ContextStack) (a : Site) (more : List Site) :
    frames .bounded xs (a :: more) = compressed (frames .growing xs (a :: more)) :=
  shorter rfl a more

theorem frames_agree (xs : ContextStack) (a : Site) (more : List Site) :
    (frames .bounded xs (a :: more)).length ≤ 2 ∧
    (frames .bounded xs (a :: more)).Sublist (frames .growing xs (a :: more)) ∧
    Agreement (frames .growing xs (a :: more)) (frames .bounded xs (a :: more)) := by
  rw [compressed_frames]
  exact compressed_spec _

/-- Even if the target inspects the raw caller stack, the growing loop
has precisely the original nested dispatch behavior. -/
theorem growing (ready : Ready h more x) :
    Runs machine h (around x more).invoke f out ↔
    Runs machine h (run .growing (around x more)) f out := by
  cases more with
  | nil =>
    obtain ⟨c,found,_,stop⟩ := ready.final
    simp only [around,run,Bind.bind,CollectionKeys.Methods.read_at found,stop]
  | cons a more => rw [dispatch ready,loop ready]

/-- The only possible difference between the two programs has now been
isolated to execution of the endpoint with the two displayed stacks.
All transfers, the realm used for error materialization, and caller
restoration are already accounted for. -/
theorem comparison (ready : Ready h (a :: more) x) :
    let endpoint := exposeThrow (lastRealm a.realm more) x.invoke
    let full := frames .growing h.contexts (a :: more)
    (Runs machine h (around x (a :: more)).invoke f out ↔
      saved machine h.contexts (stacked h full) endpoint f out) ∧
    (Runs machine h (run .bounded (around x (a :: more))) f out ↔
      saved machine h.contexts (stacked h (compressed full)) endpoint f out) := by
  refine ⟨dispatch ready,?_⟩
  rw [loop ready,compressed_frames]

/-- A pointwise witness is enough: the particular terminal outcome can
be replayed with the indicated identity choices. No global stability
premise for other heaps, dispatches or results is needed. -/
def Uniform (δ : Dispatch) (h : Heap) (p : Program Value) (f : Heap) (out : Outcome Value) :=
  ∀ xs, Runs δ (stacked h xs) p (stacked f xs) out

theorem both (ready : Ready h (a :: more) x)
    (point : Uniform machine h x.invoke f out) (published : PublishedResult out) :
    Runs machine h (around x (a :: more)).invoke (stacked f h.contexts) out ∧
    Runs machine h (run .bounded (around x (a :: more))) (stacked f h.contexts) out := by
  have final (ys : ContextStack) (r : Realm) :
      saved machine h.contexts (stacked h ys) (exposeThrow r x.invoke) (stacked f h.contexts) out := by
    refine ⟨stacked f ys,?_,rfl⟩
    cases out with
    | ok => exact (point ys).expose_normal r
    | error err =>
      apply CollectionAbrupt.expose_error.mpr
      cases err with
      | fault e => exact absurd rfl (published e)
      | _ => exact ⟨_,_,point ys,rfl,rfl⟩
  exact ⟨(dispatch ready).mpr (final _ _),(loop ready).mpr (final _ _)⟩

/-- Every nonterminal step, regardless of the source of the arguments,
enters the selected realm on a bounded stack. No bound on the number
of transfers is assumed. -/
theorem bounded {st next : Realm × Target}
    (transition : Runs δ h (step .bounded st) f (.ok (.inl next))) :
    f.contexts.head? = some (active next.1 next.2.fn) ∧ f.contexts.length ≤ 2 := by
  simp only [step,Bind.bind,Conventions.question_iff] at transition
  rcases transition with ⟨mid,v,_,tail⟩|⟨_,_,bad⟩
  · cases v with
    | inr => cases tail
    | inl x =>
      simp only [Conventions.question_iff] at tail
      rcases tail with ⟨u,c,_,tail⟩|⟨_,_,bad⟩
      · cases e : owner c with
        | none =>
          simp only [e,Conventions.question_iff] at tail
          rcases tail with ⟨_,_,_,done⟩|⟨_,_,bad⟩
          · cases done
          · contradiction
        | some r =>
          simp only [e,Conventions.question_iff] at tail
          rcases tail with ⟨_,v,go,done⟩|⟨_,_,bad⟩
          · cases done
            obtain ⟨rfl,_⟩ := (Effects.push_iff ..).mp go
            exact ⟨rfl,(compressed_spec (active r x.fn :: u.contexts)).1⟩
          · contradiction
      · contradiction
  · contradiction

end Ecma262.Runtime.Tail.Resources.Forwarding
