module

public import Ecma262.Runtime.ModuleExamples.Normative

@[expose] public section

namespace Ecma262.Runtime.ModuleExamples.Imports
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

inductive Name where
  | A | B | C | D | E

def point : Name → CodePoint
  | .A => 65 | .B => 66 | .C => 67 | .D => 68 | .E => 69

def kw : Token := ⟨[105,109,112,111,114,116],false,[]⟩
def literal (x : Name) : Token := ⟨[34,point x,34],false,[32]⟩
def semi : Token := ⟨[59],false,[]⟩
def effect (x : Name) := [kw,literal x,semi]

variable (cfg : Config)

def quoted (x : Name) (env : Grammar.Env) :
    Derivation cfg (productions cfg) env [.call .StringLiteral []] (input (literal x).text) [] := by
  refine Derivation.call (part := input [34,point x,34]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [34]) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [point x]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [34]) rfl .done)
  refine Derivation.call (part := input [point x]) (ts := input [34]) (r := ⟨[],_,_⟩)
    (.head _) (by simp) ?_ (by cases x <;> rfl) (.skip .done)
  exact Derivation.call (part := input [point x]) (ts := input [34]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := point x) (by cases x <;> rfl) .done) rfl .done

def item (x : Name) (env : Grammar.Env) (rest : Stream) :
    Derivation cfg (productions cfg) env [.call .ModuleItem []] (effect x ++ rest) rest := by
  refine Derivation.call (part := effect x) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := effect x) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := kw) rfl ?_) rfl .done
  exact Derivation.call (part := [literal x]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := literal x) (quoted cfg x _) .done)
    rfl (.skip (.word (t := semi) rfl .done))

def empty : Parse cfg .Module [] [] := by
  exact Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def one (x : Name) : Parse cfg .Module [] (effect x) := by
  refine Derivation.call (part := effect x) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := effect x) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := effect x) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (item cfg x _ []) rfl .done

def two (x y : Name) : Parse cfg .Module [] (effect x ++ effect y) := by
  refine Derivation.call (part := effect x ++ effect y) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := effect x ++ effect y) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := effect x ++ effect y) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact Derivation.call (part := effect x) (ts := effect y) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (item cfg x _ (effect y)) rfl (item cfg y _ [])

def request (x : Name) : ModuleRequest :=
  ⟨match x with
   | .A => lit "A" | .B => lit "B" | .C => lit "C" | .D => lit "D" | .E => lit "E",[]⟩

theorem entries_one (x : Name) :
    moduleSyntax (root (one cfg x)) = .ok {requests := [request x]} := by
  cases x <;> rfl

theorem entries_two :
    moduleSyntax (root (two cfg .B .C)) = .ok {requests := [request .B,request .C]} := by rfl

def leaf (r : Realm) : ModuleRecord :=
  {realm := r,code := .source (root (empty (ModuleBody.cfg r))) {} false}

def single (r : Realm) (x : Name) : ModuleRecord :=
  {realm := r,code := .source (root (one (ModuleBody.cfg r) x)) {requests := [request x]} false}

def both (r : Realm) : ModuleRecord :=
  {realm := r,code := .source (root (two (ModuleBody.cfg r) .B .C))
    {requests := [request .B,request .C]} false}

def initialHeap (r : Realm) (cycle : Bool) : Heap :=
  let h := (Async.capability r Runner.empty).setLoadingState 0 {capability := Async.top}
  let h := h.setModule a (if cycle then both r else single r .B)
  let h := h.setModule b (single r (if cycle then .A else .C))
  h.setModule c (leaf r)

def figure (cycle : Bool) : Graph := if cycle then .cycle else .chain
def scenario (cycle : Bool) : Example := if cycle then .cycle else .chain

/-- These two kernel derivations begin with Module Records formed from
the token parses above. The source-level checker additionally runs
ParseModule and initializes the realm from scratch. -/
def dispatch (r : Realm) (cycle : Bool) : Dispatch :=
  Runner.dispatch r (Runner.Modules.host r (scenario cycle).units)

def load (r : Realm) := innerModuleLoading r 0 a graphModuleLoader

structure Observations where
  edges : Option (List (List ModuleId))
  loading : Option Settlement
  visited : Option (List ModuleId)
  remaining : Option Nat
  loaded : Option (List Row)

def read (h : Heap) : Observations :=
  ⟨edges h 3, settlement h Async.top.promise, (h.loadingStates 0).map (·.visited),
    (h.loadingStates 0).map (·.pendingModulesCount), rows h 3⟩

def expected (cycle : Bool) : Observations :=
  ⟨some (figure cycle).edges,some (.fulfilled .undefined),some [a,b,c],some 0,
    some (initial 3 .unlinked)⟩

def observed {P : Heap → Outcome Unit → Prop} (s : Runner.Search P) : Option Observations :=
  match s with
  | .ok ⟨h,.ok _,_,_⟩ => some (read h)
  | _ => none

theorem loaded (r : Realm) (cycle : Bool) :
    ∃ last, Runs (dispatch r cycle) (initialHeap r cycle) (load r) last (.ok ()) ∧
      read last = expected cycle := by
  have result : observed (Runner.evaluate (dispatch r cycle) 128 {} (initialHeap r cycle)
      (load r)) = some (expected cycle) := by cases cycle <;> rfl
  generalize Runner.evaluate _ _ _ _ _ = ans at result
  cases ans with
  | error => contradiction
  | ok ans =>
    obtain ⟨last,out,_,proof⟩ := ans
    cases out with
    | error => contradiction
    | ok => exact ⟨last,proof,Option.some.inj result⟩

end Ecma262.Runtime.ModuleExamples.Imports
