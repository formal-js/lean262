module

public import Ecma262.Runtime.ExportAudit.Static

@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar

/-- The eight additional strict names in the local NamedExports rule.
The shared strictReserved table also lists yield, which is already a
ReservedWord, so its extra occurrence changes no result. -/
def additional : List (List Nat) :=
  ["implements","interface","let","package","private","protected","public","static"].map
    (fun s => s.toList.map Char.toNat)

theorem rejected_iff (s : JSString) :
    let name := (UTF16.stringToCodePoints s).map Fin.val
    rejectedName s = true ↔ name ∈ ReservedWord ∨ name ∈ additional := by
  intro name
  have extra : strictReserved = additional ++ [[121,105,101,108,100]] := rfl
  have yes : [121,105,101,108,100] ∈ ReservedWord := by decide
  simp only [rejectedName,extra,Bool.or_eq_true,List.contains_iff_mem,List.mem_append,
    List.mem_singleton]
  exact ⟨fun h => h.elim Or.inl (fun k => k.elim Or.inr
    (fun eq => .inl (by change name = _ at eq; rw [eq]; exact yes))),fun h => h.elim Or.inl (fun k => .inr (.inl k))⟩

structure Binding where
  source : JSString
  external : JSString
  quoted : Bool

def Binding.allowed (b : Binding) : Bool :=
  !b.quoted && !rejectedName b.source

def Binding.entry (req : Option ModuleRequest) (b : Binding) : ExportEntry :=
  match req with
  | none => .localBinding b.source b.external
  | some q => .indirect q (.named b.source) b.external

inductive Decoded : List Pair → List Binding → Prop where
  | nil : Decoded [] []
  | cons (original : p.source.read = .ok x) (external : p.destination.read = .ok y)
      (tail : Decoded ps bs) :
      Decoded (p :: ps) (⟨x,y,p.source.quoted⟩ :: bs)

variable {ps : List Pair} {bs : List Binding} {n : Node}

theorem Decoded.entries (d : Decoded ps bs) (req : Option ModuleRequest) :
    ps.mapM (Pair.entry req) = .ok (bs.map (Binding.entry req)) := by
  induction d with
  | nil => rfl
  | cons original external _ ih =>
    rw [List.mapM_cons,Pair.entry,original,external,ih]
    cases req <;> rfl

theorem Decoded.locals (d : Decoded ps bs) :
    ps.mapM (fun p => p.source.read) = .ok (bs.map Binding.source) := by
  induction d with
  | nil => rfl
  | cons original _ _ ih => rw [List.mapM_cons,original,ih]; rfl

theorem Decoded.names (d : Decoded ps bs) :
    ps.mapM (fun p => p.destination.read) = .ok (bs.map Binding.external) := by
  induction d with
  | nil => rfl
  | cons _ external _ ih => rw [List.mapM_cons,external,ih]; rfl

theorem Decoded.early (d : Decoded ps bs) :
    checkSources ps = if bs.all Binding.allowed then .ok () else .error .syntaxError := by
  induction d with
  | nil => rfl
  | @cons ps bs p x y original _ _ ih =>
    rw [checkSources,ih,List.all_cons,Binding.allowed,Spelling.check]
    dsimp only
    cases q : p.source.quoted with
    | true => rfl
    | false =>
      simp only [Spelling.read,q,Bool.false_eq_true,ite_false] at original
      rw [original]
      cases err : rejectedName x <;> simp [Bind.bind,Except.bind,err,pure,Except.pure] <;> rfl

theorem Decoded.local_exports (d : Decoded ps bs) (form : Declaration n (.localList body ps)) :
    moduleSyntax n =
      if bs.all Binding.allowed then
        .ok {exports := bs.map (Binding.entry none),exportedBindings := bs.map Binding.source}
      else .error .syntaxError := by
  rw [form.entries,Form.analyze,localSyntax,d.early,d.entries,d.locals]
  cases bs.all Binding.allowed <;> rfl

theorem Decoded.reexports (d : Decoded ps bs)
    (form : Declaration n (.fromModule clause (.named ps) src attrs))
    (request : requestFrom src attrs = .ok q) :
    moduleSyntax n = .ok {requests := [q],exports := bs.map (Binding.entry (some q))} := by
  rw [form.entries,Form.analyze,remoteSyntax,request]
  simp only [Remote.entries,d.entries]
  rfl

theorem star (form : Declaration n (.fromModule clause .star src attrs))
    (request : requestFrom src attrs = .ok q) :
    moduleSyntax n = .ok {requests := [q],exports := [.star q]} ∧
    exportedNames n = .ok [] ∧ exportedBindings n = .ok [] := by
  have eq : (Form.fromModule clause .star src attrs).analyze =
      .ok {requests := [q],exports := [.star q]} := by
    rw [Form.analyze,remoteSyntax,request]
    rfl
  exact ⟨form.entries.trans eq,(form.operations eq).2.2.1,(form.operations eq).2.1⟩

theorem namespace_export
    (form : Declaration n (.fromModule clause (.namespaceObject s) src attrs))
    (request : requestFrom src attrs = .ok q) (read : s.read = .ok value) :
    moduleSyntax n = .ok {requests := [q],exports := [.indirect q .namespaceObject value]} ∧
    exportedNames n = .ok [value] ∧ exportedBindings n = .ok [] := by
  have eq : (Form.fromModule clause (.namespaceObject s) src attrs).analyze =
      .ok {requests := [q],exports := [.indirect q .namespaceObject value]} := by
    rw [Form.analyze,remoteSyntax,request]
    simp only [Remote.entries,read]
    rfl
  exact ⟨form.entries.trans eq,(form.operations eq).2.2.1,(form.operations eq).2.1⟩

end Ecma262.Runtime.ExportAudit
