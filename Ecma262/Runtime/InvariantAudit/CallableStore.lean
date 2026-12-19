module

public import Ecma262.Runtime.InvariantAudit.CallableRegion

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Callable
open Invariants
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- An ordinary program can consult other common methods and update
the store. The proof carries the actual write operations, so it applies
unchanged to cells with callable slots. -/
inductive Verified (opts : ScriptSyntax.Options) (P : ObjectId → Prop)
    (Q : Heap → Outcome α → Prop) : Heap → Program α → Prop where
  | done (ok : Q h out) : Verified opts P Q h (.endWith out)
  | write (rest : Verified opts P Q (h.set i u) (k (.ok ()))) :
      Verified opts P Q h (.step (.write i u) k)
  | query {m : Method β} (common : Common m) (zone : Zone opts P h)
      (inside : P i) (legal : valid m) (scope : Local P m)
      (rest : ∀ u, h.objects i = some u → ∀ f x, Effects P h f → Answer h f i u m x →
        Verified opts P Q f (k (.ok x))) :
      Verified opts P Q h (.step (.invoke i m) k)

def Storage (P : ObjectId → Prop) (h : Heap) (o : ObjectId) (u : Cell)
    (m : Method α) (f : Heap) (out : Outcome α) : Prop :=
  Effects P h f ∧ ∃ x, out = .ok x ∧ Answer h f o u m x

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f : Heap} {o : ObjectId}
  {c : Cell} {k : Key} {m : Method β}

section
variable {Q : Heap → Outcome α → Prop}
private theorem own (z : Zone opts P h) (mem : P o) (live : h.objects o = some c)
    {next : Outcome (Option Property) → Program α}
    (rest : Verified opts P Q h (next (.ok (c.base.own k)))) :
    Verified opts P Q h (.step (.invoke o (.own k)) next) := by
  refine .query True.intro z mem True.intro True.intro ?_
  rintro t eq _ _ _ ⟨rfl,rfl⟩
  rw [live] at eq;cases eq;exact rest

private theorem parent (z : Zone opts P h) (mem : P o) (live : h.objects o = some c)
    {next : Outcome (Option ObjectId) → Program α}
    (rest : Verified opts P Q h (next (.ok c.base.prototype))) :
    Verified opts P Q h (.step (.invoke o .getProto) next) := by
  refine .query True.intro z mem True.intro True.intro ?_
  rintro t eq _ _ _ ⟨rfl,rfl⟩
  rw [live] at eq;cases eq;exact rest

private theorem inherited (z : Zone opts P h) (mem : P o) (live : h.objects o = some c)
    (link : c.base.prototype = some i) : P i := by
  have path := (z.atObject mem live).2.2
  rw [link] at path
  exact path

private theorem read_has (z : Zone opts P h) (mem : P o) (live : h.objects o = some c) :
    Verified opts P (Storage P h o c (.has k)) h (ordinaryHas o k) := by
  apply own z mem live
  dsimp [ordinaryHas,hasOwnProperty,invoke,Program.bind,Program.issue]
  cases found : c.base.own k with
  | some p => exact .done ⟨.grow (.refl _),true,rfl,fun _ _ => rfl⟩
  | none =>
    apply parent z mem live
    cases route : c.base.prototype with
    | none => exact .done ⟨.grow (.refl _),false,rfl,by simp [Answer,found]⟩
    | some i =>
      exact .query True.intro z (inherited z mem live route) True.intro True.intro
        fun _ _ _ x effect _ => .done ⟨effect,x,rfl,by simp [Answer,found]⟩

private theorem read_value (z : Zone opts P h) (mem : P o) (live : h.objects o = some c)
    (recv : Value) :
    Verified opts P (Storage P h o c (.get k recv)) h (ordinaryGet o k recv) := by
  apply own z mem live
  dsimp [ordinaryGet,invoke,Program.bind,Program.issue]
  cases found : c.base.own k with
  | some p =>
    obtain ⟨fields,e,a⟩ := p
    cases fields with
    | data v _ => exact .done ⟨.grow (.refl _),v,rfl,by simp [Answer,found]⟩
    | accessor g s =>
      obtain ⟨rfl,rfl⟩ := (show g = none ∧ s = none from (z.atObject mem live).2.1 _ _ found)
      exact .done ⟨.grow (.refl _),.undefined,rfl,by simp [Answer,found]⟩
  | none =>
    apply parent z mem live
    cases route : c.base.prototype with
    | none => exact .done ⟨.grow (.refl _),.undefined,rfl,by simp [Answer,found]⟩
    | some i =>
      exact .query True.intro z (inherited z mem live route) True.intro True.intro
        fun _ _ _ x effect _ => .done ⟨effect,x,rfl,by simp [Answer,found]⟩

private theorem set_data (z : Zone opts P h) (value receiver : Value) (inside : Receiver P receiver)
    (writable : ∀ p, c.base.own k = some p → ∃ x, p.fields = .data x true) :
    Verified opts P (Storage P h o c (.set k value receiver)) h
      (ordinarySetWithOwnDescriptor o k value receiver (some ⟨.data .undefined true,true,true⟩)) := by
  have finish {f : Heap} (yes : Bool) (effects : Effects P h f) :
      Storage P h o c (.set k value receiver) f (.ok yes) := by
    refine ⟨effects,_,rfl,?_⟩
    intro prop eq
    obtain ⟨_,p⟩ := writable _ eq
    rw [p]; trivial
  cases receiver <;> try exact .done (finish false (.grow (.refl _)))
  rename_i target
  refine .query True.intro z (show P target from inside) True.intro True.intro ?_
  rintro u _ _ _ _ ⟨rfl,rfl⟩
  dsimp [ordinarySetWithOwnDescriptor,invoke,Program.bind,Program.issue]
  cases u.base.own k with
  | none =>
    exact .query True.intro z inside True.intro True.intro
      fun _ _ _ yes effect _ => .done (finish yes effect)
  | some p =>
    rcases p with ⟨⟨_,_|_⟩|⟨_,_⟩,_,_⟩ <;> try exact .done (finish false (.grow (.refl _)))
    exact .query True.intro z inside True.intro True.intro
      fun _ _ _ yes effect _ => .done (finish yes effect)

private theorem set_value (z : Zone opts P h) (mem : P o) (live : h.objects o = some c)
    (v recv : Value) (inside : Receiver P recv) :
    Verified opts P (Storage P h o c (.set k v recv)) h (ordinarySet o k v recv) := by
  apply own z mem live
  dsimp [ordinarySet,invoke,Program.bind,Program.issue]
  cases found : c.base.own k with
  | none =>
    apply parent z mem live
    dsimp [ordinarySetWithOwnDescriptor,invoke,Program.bind,Program.issue]
    cases link : c.base.prototype with
    | none => exact set_data z v recv inside (by simp [found])
    | some i =>
      exact .query True.intro z (inherited z mem live link) True.intro inside
        fun _ _ _ x effect _ => .done ⟨effect,x,rfl,by simp [Answer,found]⟩
  | some p =>
    obtain ⟨fields,e,a⟩ := p
    cases fields with
    | accessor g s =>
      obtain ⟨rfl,rfl⟩ := (show g = none ∧ s = none from (z.atObject mem live).2.1 _ _ found)
      exact .done ⟨.grow (.refl _),false,rfl,by simp [Answer,found]⟩
    | data x write =>
      cases write
      · exact .done ⟨.grow (.refl _),false,rfl,by simp [Answer,found]⟩
      exact set_data z v recv inside (by simp [found])

private theorem cycle (z : Zone opts P h) (mem : P o) (live : h.objects o = some c)
    (target : ObjectId) :
    Verified opts P (Storage P h o c (.protoCycle target)) h (protoCycle o c target) := by
  have same : protoCycle o c target =
      (if o = target then .done true else match c.base.prototype with
        | none => .done false | some p => invoke p (.protoCycle target)) := by
    cases (z.atObject mem live).1 with
    | plain ok => simp only [protoCycle,ok.flavor];split <;> rfl
    | function kind _ _ => simp only [protoCycle,kind];split <;> rfl
  rw [same]
  split
  · exact .done ⟨.grow (.refl _),true,rfl,rfl⟩
  cases link : c.base.prototype with
  | none => exact .done ⟨.grow (.refl _),false,rfl,rfl⟩
  | some i =>
    exact .query True.intro z (inherited z mem live link) True.intro True.intro
      fun _ _ _ yes effect same => .done ⟨effect,yes,rfl,same⟩

private theorem prototype (z : Zone opts P h) (mem : P o) (live : h.objects o = some c)
    (p : Option ObjectId) (link : Route P p) :
    Verified opts P (Storage P h o c (.setProto p)) h (ordinarySetPrototypeOf o c p) := by
  unfold ordinarySetPrototypeOf
  split
  next same => exact .done ⟨.grow (.refl _),true,rfl,fun _ _ => same⟩
  split
  · exact .done ⟨.grow (.refl _),false,rfl,by simp [Answer]⟩
  next ext =>
    have open_ : c.base.extensible = true := by simpa using ext
    have effect := Effects.prototype mem live p open_ link
    cases p
    · exact .write (.done ⟨effect,true,rfl,by simp [Answer,open_]⟩)
    refine .query True.intro z link True.intro True.intro ?_
    rintro _ _ _ yes _ rfl
    cases yes
    · exact .write (.done ⟨effect,true,rfl,by simp [Answer,open_]⟩)
    exact .done ⟨.grow (.refl _),false,rfl,by simp [Answer]⟩

theorem verify_body (z : Zone opts P h) (mem : P o) (live : h.objects o = some c)
    (legal : valid m) (scope : Local P m) (body : ordinaryBody o c m = some p) :
    Verified opts P (Storage P h o c m) h p := by
  cases m <;> simp only [ordinaryBody,Option.some.injEq] at body <;>
    first | contradiction | subst p
  case setProto => exact prototype z mem live _ scope
  case prevent =>
    exact .write (.done ⟨.prevent mem live,true,rfl,rfl,
      {c with base := c.base.preventExtensions},by simp [Heap.set],rfl⟩)
  case defineOwn k d =>
    have effect := Effects.define mem live k d legal
    generalize eq : c.base.defineOwnProperty k d = change at *
    rcases change with ⟨_|_,_⟩
    · exact .done ⟨.grow (.refl _),false,rfl,by simp [Answer,eq]⟩
    · exact .write (.done ⟨effect,true,rfl,by simp [Answer,eq]⟩)
  case delete k =>
    have effect := Effects.delete mem live k
    generalize eq : c.base.delete k = change at *
    rcases change with ⟨_|_,_⟩
    · exact .done ⟨.grow (.refl _),false,rfl,by simp [Answer,eq]⟩
    · exact .write (.done ⟨effect,true,rfl,by simp [Answer,eq]⟩)
  case has => exact read_has z mem live
  case get => exact read_value z mem live _
  case set => exact set_value z mem live _ _ scope
  case protoCycle => exact cycle z mem live _
  all_goals first | exact .done ⟨.grow (.refl _),_,rfl,rfl,rfl⟩ | exact .done ⟨.grow (.refl _),_,rfl,rfl⟩

end
private def Allowed (opts : ScriptSyntax.Options) (P : ObjectId → Prop)
    (h : Heap) : Command α → Prop
  | .invoke i m => Common m ∧ Zone opts P h ∧ P i ∧ valid m ∧ Local P m
  | .write .. => True
  | _ => False

private def VerifiedStep (P : ObjectId → Prop) (h f : Heap) : Command α → Outcome α → Prop
  | .invoke i m, out => ∃ u, h.objects i = some u ∧ Storage P h i u m f out
  | .write i u, out => f = h.set i u ∧ out = .ok ()
  | _, _ => True

variable {r : Realm} {host : Host} {sort : Option Sort.Policy}

/-- No bound on recursive dispatch. A finite invocation must have
completed all of its actual prototype and receiver calls. -/
theorem sound {prog : Program α} {out : Outcome α}
    (run : Runs (engine r opts host sort) h prog f out) :
    ∀ Q, Verified opts P Q h prog → Q f out := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} _ _ _ _ _ _ => True)
    (motive_3 := fun {_} _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun {_} h op h' result _ => Allowed opts P h op → VerifiedStep P h h' op result)
  all_goals first | exact True.intro | exact fun _ => True.intro | exact fun _ _ => True.intro | skip
  case saveGenerator => intro Q cert;cases cert
  case startAsync => intro Q cert;cases cert
  case loop => intro Q cert;cases cert
  case done => intro Q cert;cases cert;assumption
  case step ih next =>
    intro Q cert
    cases cert with
    | write tail =>
      obtain ⟨rfl,rfl⟩ := ih True.intro
      exact next _ tail
    | query shared z mem legal scope tail =>
      obtain ⟨_,live,changes,_,rfl,ans⟩ := ih ⟨shared,z,mem,legal,scope⟩
      exact next _ (tail _ live _ _ changes ans)
  case write => exact ⟨rfl,rfl⟩
  case invoke found definition _ ih ok =>
    obtain ⟨shared,z,mem,legal,scope⟩ := ok
    rw [(z.atObject mem found).1.common shared] at definition
    exact ⟨_,found,ih (Storage P _ _ _ _) (verify_body z mem found legal scope definition)⟩

theorem exposed {res : Outcome β} {caller : Realm} (z : Zone opts P h) (mem : P o)
    (live : h.objects o = some c) (shared : Common m) (legal : valid m) (scope : Local P m)
    (run : Runs (engine r opts host sort) h (exposeThrow caller (invoke o m)) f res) :
    Storage P h o c m f res := by
  apply sound (P := P) run
  refine .query shared z mem legal scope ?_
  intro u found g x effects answer
  rw [live] at found; cases found
  exact .done ⟨effects,x,rfl,answer⟩

end Ecma262.Runtime.InvariantAudit.Callable
