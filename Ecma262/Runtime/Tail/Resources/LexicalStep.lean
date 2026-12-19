module

public import Ecma262.Runtime.Tail.Resources.LexicalSetup

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Lexical
open CallableAudit (code finish)
open Effects (released)
open TemplateAudit (Exact)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {δ : Dispatch} {h f : Heap} {opts : ScriptSyntax.Options} {table : Table opts}
    {fn to it value : ObjectId} {id : EnvId} {a : Arrow opts}
    {result : Outcome (ObjectId ⊕ Value)} {out : Outcome Value}
    {initial : Realm} {host : Host} {policy : Option Sort.Policy}

local notation "machine" => ecmaDispatch initial opts host policy

def atStack (h : Heap) (t : ContextStack) := {h with contexts := t}

theorem Bound.actual (b : Bound table h fn a to) :
    Runs machine h (target fn) f out ↔
      ∃ id it last, Fresh h id it ∧
        Runs machine (a.ready h fn id it)
          (exposeThrow a.home (finish (statement a.home a.tail))) last out ∧
        f = atStack last h.contexts := by
  obtain ⟨c,found,tag,realm,_⟩ := b.live
  rw [target,CallableAudit.invoked a.shape found tag realm a.compiled]
  simp only [CallableAudit.ExecutesBody,Fresh,and_assoc,atStack,Arrow.ready]

theorem Path.published (path : Path table h fn n value)
    (work : Runs machine h (target fn) f out) : Effects.PublishedResult out := by
  cases path with
  | last b _ | call b _ _ =>
    obtain ⟨_,_,_,_,run,_⟩ := b.actual.mp work
    exact Effects.exposed run

theorem Bound.shorter (b : Bound table h fn a to) (t : ContextStack) :
    Bound table (atStack h t) fn a to :=
  b.grows ⟨fun _ _ eq => eq,fun _ _ eq => eq⟩

theorem Bound.stop (b : Bound table h fn a to) (last : a.tail = false) :
    Runs machine h (target fn) f out ↔
      ∃ id it, Fresh h id it ∧ f = atStack (a.ready h fn id it) h.contexts ∧
        out = .ok (.object to) := by
  rw [b.actual,last,finish_return]
  constructor
  · rintro ⟨id,it,m,free,work,eq⟩
    have lookup := b.lookup (δ := machine) free
    have pub : ∀ {u res}, Runs machine (a.ready h fn id it) resolveThisBinding u res →
        Effects.PublishedResult res := by
      intro u res exec
      obtain ⟨rfl,rfl⟩ := (lookup _ _).mp exec
      intro _ no; cases no
    obtain ⟨rfl,rfl⟩ := (lookup _ _).mp ((Effects.expose_iff pub).mp work)
    exact ⟨id,it,free,eq,rfl⟩
  · rintro ⟨id,it,free,rfl,rfl⟩
    exact ⟨id,it,_,free,((b.lookup free _ _).mpr ⟨rfl,rfl⟩).expose_normal _,rfl⟩

theorem Bound.forward (b : Bound table h fn a to) (tail : a.tail = true)
    (rest : Path table h to n value) :
    Runs machine h (target fn) f out ↔
      ∃ id it last, Fresh h id it ∧
        Runs machine (released (a.ready h fn id it)) (target to) last out ∧
        f = atStack last h.contexts := by
  rw [b.actual,tail]
  apply exists_congr
  intro id
  apply exists_congr
  intro it
  apply exists_congr
  intro last
  apply and_congr_right
  intro free
  apply and_congr_left
  intro _
  have p : Path table (released (a.ready h fn id it)) to n value :=
    rest.grows (free.grows a fn _)
  obtain ⟨c,found,yes⟩ := p.live
  have stage {u res} :
      Runs machine (a.ready h fn id it) (finish (statement a.home true)) u res ↔
        Runs machine (released (a.ready h fn id it)) (target to) u res :=
    call _ (b.lookup free) found yes
  exact (Effects.expose_iff (fun work => p.published (stage.mp work))).trans stage

theorem Bound.stop_step (b : Bound table h fn a to) (last : a.tail = false) :
    Runs δ h (step table fn) f result ↔
      ∃ id it, Fresh h id it ∧ f = a.ready (short h) fn id it ∧
        result = .ok (.inr (.object to)) := by
  rw [setup b.selected,last]
  apply exists_congr
  intro id
  apply exists_congr
  intro it
  apply and_congr_right
  intro free
  exact exit_return ((b.shorter (inheritedFrame h.contexts)).lookup free) _ _

theorem Bound.call_step (b : Bound table h fn a to) (tail : a.tail = true)
    (active : ∃ c, h.objects to = some c ∧ c.callable = true) :
    Runs δ h (step table fn) f result ↔
      ∃ id it, Fresh h id it ∧ f = released (a.ready (short h) fn id it) ∧
        result = .ok (.inl to) := by
  rw [setup b.selected,tail]
  apply exists_congr
  intro id
  apply exists_congr
  intro it
  apply and_congr_right
  intro free
  obtain ⟨c,found,yes⟩ := active
  have live : (a.ready (short h) fn id it).objects to = some c :=
    (free.grows a fn []).1 _ _ found
  exact exit_call ((b.shorter (inheritedFrame h.contexts)).lookup free) live yes _ _

end Ecma262.Runtime.Tail.Resources.Lexical
