module

public import Ecma262.Runtime.Runner.Suspension

@[expose] public section

namespace Ecma262.Runtime.Runner.Indexed
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

structure Checked (rel : Heap → Outcome α → Prop) extends Answer rel where
  tables : Tables
  indexed : Valid tables heap

abbrev Find (rel : Heap → Outcome α → Prop) := Except String (Checked rel)
abbrev Searcher (δ : Dispatch) :=
  {α : Type} → Supply → (h : Heap) → (p : Program α) → (t : Tables) → Valid t h → Find (Runs δ h p)

def plain {δ : Dispatch} (run : Searcher δ) : Evaluate δ :=
  fun {_} s h p => (run s h p (initial h) (start h)).map Checked.toAnswer

/-- Replacing the indexed lookup functions leaves the whole semantic result
unchanged. This includes the two closures tracking buffer detachments
and for-in enumerations that are updated alongside a property write. -/
def pack {rel : Heap → Outcome α → Prop} (a : Answer rel) (t : Tables)
    (ok : Valid t a.heap) : Checked rel :=
  ⟨⟨install t a.heap ok,a.result,a.next,by rw [ok.same]; exact a.proof⟩,
   t,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩⟩

def step (δ : Dispatch) (frames : Frames δ) (run : Searcher δ)
    (fuel : Nat) (s : Supply) (h : Heap) (t : Tables) (ok : Valid t h) :
    {α : Type} → (cmd : Command α) → Find (Executes δ h cmd)
  | _, .invoke o m =>
    match found : h.objects o with
    | none => .error s!"missing receiver {o.id}"
    | some c =>
      let v := entry ok o c found
      let selected := frames.resolve h.contexts o v.val m
      have eq : selected.val = δ.body h.contexts o c m := by
        rw [selected.property,v.property]
      match body : selected.val with
      | none => .error s!"no method on {o.id}"
      | some p => do
        let valid := ok.remembered o v.val (by rw [v.property]; exact found)
        let a ← run s h p _ valid
        return ⟨⟨a.heap,a.result,a.next,.invoke found (eq.symm.trans body) a.proof⟩,a.tables,a.indexed⟩
  | _, .directEval r v strict =>
    match found : δ.eval r v strict with
    | some body => do
      let a ← run s h body t ok
      return ⟨⟨_,_,a.next,.directEval found a.proof⟩,a.tables,a.indexed⟩
    | none => .error "direct eval unavailable"
  | _, .ensureCompile req => do
    let a ← run s h (δ.host.ensureCompile req) t ok
    if valid : Host.normalOrThrow a.result then
      return ⟨⟨_,_,a.next,.ensureCompile a.proof valid⟩,a.tables,a.indexed⟩
    else throw "invalid completion from HostEnsureCanCompileStrings"
  | _, .driveGenerator g input => do
    let a ← Segment.driveTracked δ frames (plain run) fuel s h g input
    return pack a.toAnswer _ (a.changes.valid ok)
  | _, cmd => do
    let a ← Segment.dispatch δ frames (plain run) fuel s h cmd
    if safe : direct cmd then
      return pack a _ (ok.next safe a.proof)
    else
      return ⟨a,initial a.heap,start a.heap⟩

def iterations (δ : Dispatch) (run : Searcher δ) (body : σ → Program (σ ⊕ β)) :
    Nat → Supply → (h : Heap) → (state : σ) → (t : Tables) → Valid t h →
      Find (Repeats δ h state body)
  | 0, _, _, _, _, _ => .error "iteration search exhausted"
  | fuel+1, s, h, state, t, ok => do
    let ⟨⟨mid,response,next,step⟩,tables,valid⟩ ← run s h (body state) t ok
    match response, step with
    | .error _, proof => return ⟨⟨_,_,next,.abrupt proof⟩,tables,valid⟩
    | .ok (.inr _), proof => return ⟨⟨_,_,next,.stop proof⟩,tables,valid⟩
    | .ok (.inl more), proof =>
      let a ← iterations δ run body fuel next mid more tables valid
      return ⟨⟨a.heap,a.result,a.next,.more proof a.proof⟩,a.tables,a.indexed⟩

/-- Carry the derivation prefix in Prop, so a continuing iteration needs
no return frame. The limit and the order of body evaluations stay fixed. -/
def advance (δ : Dispatch) (run : Searcher δ) (body : σ → Program (σ ⊕ β))
    (goal : Heap → Outcome β → Prop) :
    Nat → Supply → (h : Heap) → (state : σ) → (t : Tables) → Valid t h →
      (∀ f out, Repeats δ h state body f out → goal f out) → Find goal
  | 0, _, _, _, _, _, _ => .error "iteration search exhausted"
  | fuel+1, s, h, state, t, ok, prefixProof =>
    match run s h (body state) t ok with
    | .error reason => .error reason
    | .ok ⟨⟨mid,response,next,step⟩,tables,valid⟩ =>
      match response, step with
      | .error _, proof => .ok ⟨⟨_,_,next,prefixProof _ _ (.abrupt proof)⟩,tables,valid⟩
      | .ok (.inr _), proof => .ok ⟨⟨_,_,next,prefixProof _ _ (.stop proof)⟩,tables,valid⟩
      | .ok (.inl more), proof =>
        advance δ run body goal fuel next mid more tables valid
          (fun f out rest => prefixProof f out (.more proof rest))

theorem advance_eq (δ : Dispatch) (run : Searcher δ) (body : σ → Program (σ ⊕ β))
    (goal : Heap → Outcome β → Prop) (fuel : Nat) (s : Supply) (h : Heap) (state : σ)
    (t : Tables) (ok : Valid t h)
    (pre : ∀ f out, Repeats δ h state body f out → goal f out) :
    advance δ run body goal fuel s h state t ok pre =
      (iterations δ run body fuel s h state t ok).map
        (fun a => ⟨⟨a.heap,a.result,a.next,pre _ _ a.proof⟩,a.tables,a.indexed⟩) := by
  induction fuel generalizing h state t s with
  | zero => rfl
  | succ fuel ih =>
    rw [iterations,advance]
    cases run s h (body state) t ok with
    | error => rfl
    | ok a =>
      rcases a with ⟨⟨mid,(_ | (_ | _)),ns,proof⟩,tables,valid⟩ <;> try rfl
      rename_i more
      simp only [Except.map,Bind.bind,Except.bind]
      rw [ih]
      cases iterations δ run body fuel ns mid more tables valid <;> rfl

def steady (δ : Dispatch) (run : Searcher δ) (body : σ → Program (σ ⊕ β))
    (fuel : Nat) (s : Supply) (h : Heap) (state : σ) (t : Tables) (ok : Valid t h) :
    Find (Repeats δ h state body) :=
  advance δ run body _ fuel s h state t ok (fun _ _ proof => proof)

@[csimp] theorem iterations_steady : @iterations = @steady := by
  funext σ β δ run body fuel s h state t ok
  rw [steady,advance_eq]
  cases iterations δ run body fuel s h state t ok <;> rfl

/-- The same finite proof search using indexed heaps across calls and
loop iterations. For an opaque call or host hook that can run arbitrary
code, the returned heap itself becomes the next base. -/
def search (δ : Dispatch) (frames : Frames δ) : Nat → Searcher δ
  | 0, _, _, _, _, _, _ => .error "execution search exhausted"
  | _+1, _, s, h, .endWith result, t, ok => .ok ⟨⟨h,result,s,.done⟩,t,ok⟩
  | fuel+1, _, s, h, .step cmd next, t, ok => do
    let a ← step δ frames (search δ frames fuel) fuel s h t ok cmd
    let b ← search δ frames fuel a.next a.heap (next a.result) a.tables a.indexed
    return ⟨⟨b.heap,b.result,b.next,.step a.proof b.proof⟩,b.tables,b.indexed⟩
  | fuel+1, _, s, h, .loop state body next, t, ok => do
    let a ← iterations δ (search δ frames fuel) body (fuel+1) s h state t ok
    let b ← search δ frames fuel a.next a.heap (next a.result) a.tables a.indexed
    return ⟨⟨b.heap,b.result,b.next,.loop a.proof b.proof⟩,b.tables,b.indexed⟩
  | fuel+1, _, s, h, .saveGenerator g ctx task next, _, ok =>
    match free : h.generators g with
    | none => do
      let b ← search δ frames fuel s (h.storeFrame g (some ⟨ctx,fun _ => task⟩))
        (next (.ok ())) _ (ok.store g _)
      return ⟨⟨b.heap,b.result,b.next,.saveGenerator free b.proof⟩,b.tables,b.indexed⟩
    | some _ => .error "generator continuation already present"
  | fuel+1, _, s, h, .startAsync ctx cap task next, _, _ => do
    let a ← Segment.start δ frames (plain (search δ frames fuel)) fuel s h ctx cap task
    let b ← search δ frames fuel a.next a.heap (next (.ok ())) (initial a.heap) (start a.heap)
    return ⟨⟨b.heap,b.result,b.next,.startAsync a.proof b.proof⟩,b.tables,b.indexed⟩

end Ecma262.Runtime.Runner.Indexed
