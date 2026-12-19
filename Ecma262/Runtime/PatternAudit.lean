module

public import Ecma262.Runtime.PatternAudit.Output
public import Ecma262.RegExp.PatternSyntaxAudit

@[expose] public section

/-! Pattern Semantics. A successful constructor parse and its actual
installed matcher, in the BMP, Unicode or UnicodeSets interpretation.
Every successful execution on the created object is related to typed
character ranges, the original UTF-16 substrings, and the writes made
by RegExpBuiltinExec. -/
namespace Ecma262.Runtime.PatternAudit
open RegExp RegExpReplaceAudit RegExpInstances
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

/-- The BMP rewrite of the entire pattern is an identity when no source
character is supplementary. In the other case it exposes each code unit,
including any surrogate code points already present in the source. -/
theorem literal (ps : Grammar.Source) (u v : Bool) :
    literalPatternText ps u v =
      if u || v then ps
      else if ps.any (fun p => decide (65536 ≤ p.val)) then
        (ps.flatMap UTF16.encode).map UTF16.single
      else ps := by
  unfold literalPatternText
  split
  · rfl
  split
  · rfl
  · rename_i absent
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.any_cons,Bool.or_eq_true,decide_eq_true_eq,not_or] at absent
      have low := Nat.lt_of_not_ge absent.1
      simp only [List.flatMap_cons, List.map_append, ih absent.2]
      rw [UTF16.encode,dite_eq_left low]
      rfl

variable {δ : Dispatch} {r : Realm} {h final : Heap} {obj arr : ObjectId}
  {s src mods : JSString} {tree : Grammar.Node} {slots : Slots} {i : Nat}

theorem parse_domain (r : Realm) (src mods : JSString) (result : Option Grammar.Node) :
    Parsed r src mods result ↔
    ParsePattern r.browser ((characters (modeOf mods) src).map (point (modeOf mods)))
      (mods.val.contains 117) (mods.val.contains 118) result := by
  rw [points]; rfl

/-- The actual success result, including writes on the returned array,
the reported start offset and its exact relation to the matched segment. -/
def Observation (δ : Dispatch) (r : Realm) (s : JSString) (slots : Slots)
    (i : Nat) (arr : ObjectId) : Prop :=
  ∃ j result mid, Attempts slots s j result i ∧
    Published δ r mid s (slots.start s j) result slots.pattern (slots.flags.val.contains 100) arr ∧
    ∃ w : Hit (modeOf slots.flags) s j (countLeftCapturingParensWithin slots.pattern) result,
      result.captures.length < 2^32 - 1 ∧
      (StringFn.interval s (slots.start s j) result.stop).val =
        segment (modeOf slots.flags) s
          (position (modeOf slots.flags) s j w.valid).val w.state.index

/-- No alignment of the initial lastIndex is needed. A start inside a
surrogate pair is reported as the start of the pair. -/
theorem Done.observe (done : Done δ r obj s slots i h final arr)
    (parsed : ParsePattern slots.annexB (text slots.source (hasEitherUnicodeFlag (modeOf slots.flags)))
      (slots.flags.val.contains 117) (slots.flags.val.contains 118) (some slots.pattern)) :
    Observation δ r s slots i arr := by
  obtain ⟨j,res,mid,tried,_,ran⟩ := done
  obtain ⟨w⟩ := hit tried.last
  refine ⟨j,res,mid,tried,published ran,w,?_,w.reported.2⟩
  rw [w.count_eq]
  exact (PatternSyntaxAudit.checks parsed).1

def initialized (h : Heap) (obj proto : ObjectId) (r : Realm) (src mods : JSString)
    (tree : Grammar.Node) :=
  afterInit (afterAlloc h obj proto) obj (install (allocated proto) r src mods tree) true

/-- Creation, exact matcher selection, skipped attempts and publication.
The only allocation premise is for RegExpAlloc itself. Result-array
allocation and all effects are recovered from the execution. -/
theorem constructor (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) {proto : ObjectId} {mid : Heap}
    (selected : Runs (ecmaDispatch caller opts host policy) h
      (getPrototypeFromConstructor r r.regExpConstructor Realm.regExpProto) mid (.ok proto))
    (fresh : mid.objects obj = none) (valid : validFlags mods = true)
    (parsed : Parsed r src mods (some tree)) :
    let d := ecmaDispatch caller opts host policy
    let heap := initialized mid obj proto r src mods tree
    let slots : Slots := ⟨src,mods,tree,r.browser⟩
    Runs d h (regExpCreate r (.string src) (.string mods)) heap (.ok obj) ∧
    (∀ s final arr, Runs d heap (regExpBuiltinExec r obj s) final (.ok (some arr)) ↔
       Done d r obj s slots 0 heap final arr) ∧
    ∀ s final arr, Runs d heap (regExpBuiltinExec r obj s) final (.ok (some arr)) →
      Observation d r s slots 0 arr := by
  intro d heap slots
  have ordinary : OrdinaryMethods d := RegExpInstances.ecma caller opts host policy
  let cell := reset (install (allocated proto) r src mods tree)
  have live : heap.objects obj = some cell := Heap.get_set _ _ _
  have law (s final arr) : Runs d heap (regExpBuiltinExec r obj s) final (.ok (some arr)) ↔
      Done d r obj s slots 0 heap final arr := by
    rw [ordinary_iff (i := 0) (w := true) (slots := slots) ordinary live rfl rfl rfl
      (by decide) rfl,ite_self]
  exact ⟨RegExpInstances.create ordinary selected fresh valid parsed,law,
    fun s final arr ran => ((law s final arr).mp ran).observe parsed⟩


/-- Construct an actual successful result with one participating unnamed
capture. The premises are a valid parsed pattern, a successful result
of its checked first match, and the two fresh object addresses. -/
theorem single_capture (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) {proto : ObjectId} {mid : Heap}
    (selected : Runs (ecmaDispatch caller opts host policy) h
      (getPrototypeFromConstructor r r.regExpConstructor Realm.regExpProto) mid (.ok proto))
    (fresh : mid.objects obj = none) (free : mid.objects arr = none) (diff : arr ≠ obj)
    (valid : validFlags mods = true) (parsed : Parsed r src mods (some tree))
    (unchanged : needsIndex ⟨src,mods,tree,r.browser⟩ = false)
    (unindexed : mods.val.contains 100 = false)
    (names : RegExpResults.resultCaptureNames tree = some [none])
    (plain : tree.contains .GroupName = false) {stop : Nat} {group : MatchRecord}
    (eq : RegExp.matchAt ⟨src,mods,tree,r.browser⟩ s 0 = some (some ⟨stop,[some group]⟩)) :
    let d := ecmaDispatch caller opts host policy
    let heap := initialized mid obj proto r src mods tree
    Runs d h (regExpCreate r (.string src) (.string mods)) heap (.ok obj) ∧
      ∃ last, Runs d heap (regExpBuiltinExec r obj s) last (.ok (some arr)) ∧
      last.objects arr = some (Output.output r s 0 (StringFn.interval s 0 stop)
        (StringFn.interval s group.start group.stop)) := by
  intro d heap
  obtain ⟨create,law,_⟩ := constructor caller opts host policy selected fresh valid parsed
  obtain ⟨w⟩ := hit eq
  have one : countLeftCapturingParensWithin tree = 1 := w.count_eq.symm
  have whole : matchBounds s ⟨0,stop⟩ = true := decide_eq_true ⟨Nat.zero_le _,w.endBound⟩
  have range : matchBounds s group = true := by
    rcases w.group 0 (by change 0 < countLeftCapturingParensWithin tree; omega) with
      ⟨_,impossible⟩|⟨c,_,_,e,_⟩
    · cases impossible
    · change some (some group) = some (some (record _ _ c)) at e
      rw [Option.some.inj (Option.some.inj e)]
      exact capture_bounds c
  have avail : heap.objects arr = none := by
    simp [heap,initialized,afterInit,afterAlloc,Heap.get_other _ _ _ _ diff,free]
  obtain ⟨last,ran,endCell⟩ := Output.array (TemplateAudit.ecma caller opts host policy)
    r s 0 stop group tree one names plain whole range avail
  refine ⟨create,last,(law s _ _).mpr ⟨0,_,heap,.found eq,?_,?_⟩,endCell⟩
  · rw [Update,ite_eq_right (by rw [unchanged]; decide)]
    exact ⟨rfl,rfl⟩
  · simpa only [unindexed,Slots.start,matchStart_zero] using ran

end Ecma262.Runtime.PatternAudit
