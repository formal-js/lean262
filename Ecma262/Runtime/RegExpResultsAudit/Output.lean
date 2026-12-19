module

public import Ecma262.Runtime.RegExpResultsAudit.Indices

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpResultsAudit
open RegExp (MatchRecord MatchResult)
open RegExpInstances (OrdinaryMethods)
open DestructuringAudit.Fresh (Ready data)
open PatternAudit.Output (put)
open TemplateAudit (Arrays Exact)
open RegExpResults
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj arr id fn : ObjectId} {c : Cell}
    {root h mid f : Heap} {s : JSString} {v : Value} {n i j t : Nat}
    {groups : Option ObjectId} {has : Bool} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {tree : Grammar.Node} {rs : List Row} {ns : List Name} {d : Bool} {m : MatchResult}

def finish (r : Realm) (has : Bool) (j t : Nat) (rs : List Row) (arr : ObjectId) :
    Bool → Recipe ObjectId
  | false => immediate arr
  | true => thenDo (indices r has j t rs) fun a =>
      thenDo (store arr (key "indices") (.object a)) fun _ => immediate arr

/-- Complete heap construction in order. Metadata and the whole match
come first, followed by capture strings and named values. If requested
an independent indices array and dictionary are then built. -/
def output (r : Realm) (s : JSString) (j t : Nat) (rs : List Row) (has d : Bool) :
    Recipe ObjectId :=
  thenDo (fresh (ArrayInstances.initial r (rs.length+1))) fun a =>
  thenDo (store a (key "index") (.number (.ofInt j))) fun _ =>
  thenDo (store a (key "input") (.string s)) fun _ =>
  thenDo (store a (key "0") (.string (StringFn.interval s j t))) fun _ =>
  thenDo (attach a has) fun g =>
  thenDo (strings s a g 1 rs) fun _ =>
  finish r has j t rs a d

def Published (h : Heap) (n : Nat) (f : Heap) (a : ObjectId) : Prop :=
  ∃ g, State h a g n f

private theorem fill (ordinary : OrdinaryMethods δ) (arrays : Arrays δ)
    (legal : Legal s (tree.contains .GroupName) [] rs)
    (count : RegExp.countLeftCapturingParensWithin tree = rs.length)
    (names : resultCaptureNames tree = some (rs.map Row.name))
    (bound : rs.length < 2^32 - 1) (range : j ≤ t ∧ t ≤ s.val.length) :
    Sim δ h (regExpResultArray r s j ⟨t,rs.map Row.capture⟩ tree d)
      (output r s j t rs (tree.contains .GroupName) d) (Published h (rs.length+1)) := by
  have whole : matchBounds s ⟨j,t⟩ = true := decide_eq_true range
  simp only [regExpResultArray,getMatchString,whole,names,count,List.length_map,bound,↓reduceIte,
    and_self,Bind.bind,output]
  refine (start (by omega : rs.length+1 < 2^32) r δ h).bind ?_
  intro m a st
  refine (st.attribute arrays (k := key "index") (by decide) (by decide +kernel)
    (.number (.ofInt j))).chain ?_
  intro z _ state
  refine (State.attribute state arrays (k := key "input") (by decide) (by decide +kernel)
    (.string s)).chain ?_
  intro q _ next
  refine (State.add next arrays (k := key "0") (by decide)
    (by rw [show Ordinary.arrayIndex (key "0") = some 0 by decide +kernel]; simp)
    (.string (StringFn.interval s j t))).chain ?_
  intro u _ zero
  refine (State.attach zero arrays (tree.contains .GroupName)).bind ?_
  rintro o g ⟨ready,flag⟩
  have caps := capture_loop ready ordinary arrays flag legal (by omega)
  have eq : (thenDo (strings s a g 1 rs) fun _ => finish r (tree.contains .GroupName) j t rs a d) =
      thenDo (thenDo (strings s a g 1 rs) fun _ => immediate (rs.map Row.selected))
        (fun _ => finish r (tree.contains .GroupName) j t rs a d) := by rw [assoc];simp only [left]
  rw [eq]
  refine caps.bind ?_
  rintro y _ ⟨live,rfl⟩
  cases d
  · exact Sim.done ⟨g,live⟩
  · refine (indices_iff r y ordinary arrays legal bound range).bind ?_
    intro last b kept
    exact ((live.later kept).attribute arrays (k := key "indices")
      (by decide) (by decide +kernel) (.object b)).chain fun _ _ ok => Sim.done ⟨g,ok⟩

structure Layout (s : JSString) (tree : Grammar.Node) (m : MatchResult) (ns : List Name) : Prop where
  count : RegExp.countLeftCapturingParensWithin tree = m.captures.length
  small : m.captures.length < 2^32-1
  names : resultCaptureNames tree = some ns
  valid : Valid s (tree.contains .GroupName) m.captures ns

def produce (r : Realm) (s : JSString) (j : Nat) (m : MatchResult) (tree : Grammar.Node)
    (ns : List Name) (d : Bool) :=
  output r s j m.stop (rows [] m.captures ns) (tree.contains .GroupName) d

theorem Layout.build (layout : Layout s tree m ns) (ordinary : OrdinaryMethods δ) (arrays : Arrays δ)
    (range : j ≤ m.stop ∧ m.stop ≤ s.val.length) :
    Sim δ h (regExpResultArray r s j m tree d) (produce r s j m tree ns d)
      (Published h (m.captures.length+1)) := by
  obtain ⟨legal,caps,names⟩ := layout.valid.layout (seen := []) (by simp)
  have size := congrArg List.length caps
  rw [List.length_map] at size
  have ok := fill (r := r) (h := h) (d := d) ordinary arrays legal
    (layout.count.trans size.symm) (layout.names.trans (congrArg some names.symm))
    (size.symm ▸ layout.small) range
  rw [caps,size] at ok
  exact ok

/-- A reversed or out-of-bounds range has no result, including abrupt
completions. All other outcomes are described by the concrete recipe. -/
theorem Layout.result_iff (layout : Layout s tree m ns) (ordinary : OrdinaryMethods δ) (arrays : Arrays δ)
    {out : Outcome ObjectId} :
    Runs δ h (regExpResultArray r s j m tree d) f out ↔
      (j ≤ m.stop ∧ m.stop ≤ s.val.length) ∧
        ∃ a, produce r s j m tree ns d h f a ∧ out = .ok a := by
  constructor
  · intro run
    have range := RegExpExecAudit.bounds arrays run
    exact ⟨range,((layout.build ordinary arrays range).iff _ _).mp run⟩
  · exact fun ⟨range,last⟩ => ((layout.build ordinary arrays range).iff _ _).mpr last

end Ecma262.Runtime.RegExpResultsAudit
