module

public import Ecma262.Runtime.SourceTranslation.Statements
public import Ecma262.Runtime.Modules

@[expose] public section

namespace Ecma262.Runtime.SourceTranslation
open Grammar ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

inductive ModuleItems : Node → Prop where
  | first (item : Item x) : ModuleItems
      (.production .ModuleItemList ts ρ [.production .ModuleItem us σ [x]])
  | more (prior : ModuleItems xs) (item : Item x) : ModuleItems
      (.production .ModuleItemList ts ρ [xs,.production .ModuleItem us σ [x]])

inductive Module : Node → Prop where
  | empty : Module (.production .Module ts ρ [])
  | body (items : ModuleItems xs) :
      Module (.production .Module ts ρ [.production .ModuleBody us σ [xs]])

variable {n x : Node} {r : Realm} {opts : Options}

theorem ModuleItems.neutral (items : ModuleItems n) : Neutral n := by
  induction items with
  | first item =>
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    exact .parent (by decide) (by simpa using item.neutral)
  | more _ item ih =>
    apply Neutral.parent (by decide)
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨ih,.parent (by decide) (by simpa using item.neutral)⟩

theorem Module.neutral (form : Module n) : Neutral n := by
  cases form with
  | empty => exact .parent (by decide) (by simp)
  | body items =>
    apply Neutral.parent (by decide)
    rw [List.forall_mem_singleton]
    exact .parent (by decide) (by simpa using items.neutral)

theorem Item.entries (item : Item n) :
    moduleSyntax (.production .ModuleItem ts ρ [n]) = .ok {} := by
  cases item <;> rfl

theorem ModuleItems.entries (items : ModuleItems n) : moduleSyntax n = .ok {} := by
  induction items with
  | first item => exact item.entries
  | @more xs x ts ρ us σ prior item ih =>
    have entry := item.entries (ts := us) (ρ := σ)
    suffices eq : moduleSyntax (.production .ModuleItemList ts ρ
        [xs,.production .ModuleItem us σ [x]]) = (do
            let prev ← moduleSyntax xs
            let last ← moduleSyntax (.production .ModuleItem us σ [x])
            return prev.append last) by
      rw [eq,ih,entry]
      rfl
    cases prior <;> rfl

theorem Module.entries (form : Module n) : moduleSyntax n = .ok {} := by
  cases form with
  | empty => rfl
  | body items =>
    have e := items.entries
    cases items <;> exact e

open Declarations

theorem Item.no_names (item : Item n) (r : Realm) (opts : Options) :
    scopes (.production .ModuleItem ts ρ [n]) = .ok (.same {}) := by
  cases item
  case block body =>
    rename_i xs a b c d e f g i l z
    have h := ((body.ready r opts).block (ts := a) (ρ := b) (us := c) (σ := d)
      (vs := e) (τ := f) (ws := g) (φ := i) (l := l) (e := z)).scopes
    unfold scopes at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,h]
    rfl
  all_goals rfl

theorem ModuleItems.no_names (items : ModuleItems n) (r : Realm) (opts : Options) :
    scopes n = .ok (.same {}) := by
  induction items with
  | @first x ts ρ us σ item =>
    have h := item.no_names (ts := us) (ρ := σ) r opts
    unfold scopes at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,h]
    rfl
  | @more xs x ts ρ us σ prior item ih =>
    have h := item.no_names (ts := us) (ρ := σ) r opts
    unfold scopes at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,ih,h]
    cases prior <;> rfl

theorem Module.valid_names (form : Module n) (r : Realm) (opts : Options) :
    ModuleBody.validateNames {} n = .ok .unit := by
  suffices h : scopes n = .ok (.same {}) by
    simp only [ModuleBody.validateNames,lexicallyDeclaredNames,varDeclaredNames,h]
    rfl
  cases form with
  | empty => rfl
  | body items =>
    have h := items.no_names r opts
    unfold scopes at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.fold,Node.foldChildren,
      Node.foldChildren,h]
    cases items <;> rfl

def Members (xs : List Node) := ∀ x ∈ xs, Item x ∧ fullyRefined x = true

theorem sub_ready {child : Node} (ready : fullyRefined n = true) (mem : child ∈ n.children) :
    fullyRefined child = true := ((Supplemental.complete_iff n).mp ready).2 child mem

theorem ModuleItems.members (items : ModuleItems n) (ready : fullyRefined n = true) :
    Members (ModuleBody.items n) := by
  induction items with
  | first item =>
    have complete := sub_ready (sub_ready ready (.head _)) (.head _)
    exact fun _ mem => (List.mem_singleton.mp mem).symm ▸ And.intro item complete
  | @more xs x ts ρ us σ _ item ih =>
    have complete := sub_ready (sub_ready ready (.tail _ (.head _))) (.head _)
    have prev := ih (sub_ready ready (.head _))
    change Members (ModuleBody.items xs ++ ([x] ++ []))
    intro y mem
    rcases List.mem_append.mp mem with head|last
    · exact prev y head
    · cases List.mem_singleton.mp last
      exact ⟨item,complete⟩

theorem Module.members (form : Module n) (ready : fullyRefined n = true) :
    Members (ModuleBody.items n) := by
  cases form with
  | empty => exact fun _ h => nomatch h
  | @body xs ts ρ us σ items =>
    change Members ((ModuleBody.items xs ++ []) ++ [])
    rw [List.append_nil,List.append_nil]
    exact items.members (sub_ready (sub_ready ready (.head _)) (.head _))

theorem Item.compile (item : Item n) (ready : fullyRefined n = true) (index : Nat) :
    ∃ run, ModuleBody.item r index n opts = .ok (simple run) := by
  obtain ⟨run,compiled⟩ := item.gives r opts
  have allowed : runtimeCoversReady n = true := by
    rw [runtimeCoversReady_eq,Supplemental.normalize_complete ready,ready]
  have translated : translateBody r (ModuleBody.cfg r) opts n [index] = .ok (.body (simple run)) := by
    unfold Gives at compiled
    simp [translateBody,allowed,compiled]
  refine ⟨run,?_⟩
  cases item <;> simp only [ModuleBody.item,translated] <;> rfl

theorem Members.compile {xs : List Node} (members : Members xs) (r : Realm) (opts : Options)
    (start : Nat) :
    ∃ runs : List IR.Stmt, ((xs.zipIdx start).mapM fun (n,i) => ModuleBody.item r i n opts) =
      .ok (runs.map simple) := by
  induction xs generalizing start with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨item,ready⟩ := members x (.head _)
    obtain ⟨run,compiled⟩ := item.compile (r := r) (opts := opts) ready start
    obtain ⟨runs,rest⟩ := ih (fun y m => members y (.tail _ m)) (start+1)
    refine ⟨run :: runs,?_⟩
    simp only [List.zipIdx_cons,List.mapM_cons,compiled,rest]
    rfl

theorem block_names (runs : List IR.Stmt) :
    blockNames (ScriptBody.list (runs.map simple)) = [] := by
  induction runs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem module (r : Realm) (opts : Options) {source : Source}
    (parse : ASI.RefinedText (ModuleBody.cfg r) .Module [] source n) (form : Module n) :
    ∃ code, ModuleBody.compile r n opts = .ok code := by
  obtain ⟨runs,parts⟩ := (form.members parse.complete).compile r opts 0
  obtain ⟨br,ct,_,_,vars⟩ := closed_list runs
  have safe := form.neutral
  have newTarget := (safe.contains .NewTarget (by decide)).2
  have superCall := (safe.contains .SuperCall (by decide)).2
  have superProp := (safe.contains .SuperProperty (by decide)).2
  simp only [ModuleBody.compile,form.entries,safe.validLabels,parts,Bind.bind,Except.bind,
    containsOutsideFunction,newTarget,superCall,superProp,safe.privateValid,form.valid_names r opts,blockVars,
    br,ct,vars,ite_true,Bool.not_true]
  exact ⟨_,rfl⟩

end Ecma262.Runtime.SourceTranslation
