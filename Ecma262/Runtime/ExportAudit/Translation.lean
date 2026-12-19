module

public import Ecma262.Runtime.ExportAudit.Restore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {tree : Node} {entries : ModuleSyntax} {xs : List Article}
  {r : Realm} {opts : Options} {code : ModuleBody.Code}

private def add (a : ModuleResult ModuleSyntax) (x : Article) : ModuleResult ModuleSyntax := do
  return (← a).append (← x.analyze)

/-- No sorting or deduplication of export entries. The left fold combines
only successful records and preserves the first error. -/
def summarize : List Article → ModuleResult ModuleSyntax
  | [] => .ok {}
  | x :: xs => xs.foldl add x.analyze

private theorem snoc (nonempty : xs ≠ []) (x : Article) :
    summarize (xs ++ [x]) = add (summarize xs) x := by
  cases xs with
  | nil => contradiction
  | cons => simp [summarize,List.foldl_append]

theorem Articles.summary (a : Articles tree xs) : moduleSyntax tree = summarize xs := by
  induction a with
  | first i =>
    have eq := i.static
    cases i <;> exact eq
  | @more prior xs last x ts ρ p i ih =>
    have eq : moduleSyntax (.production .ModuleItemList ts ρ [prior,last]) = (do
        let before ← moduleSyntax prior
        let next ← moduleSyntax last
        return before.append next) := by cases p <;> cases i <;> rfl
    rw [eq,ih,i.static,snoc (by cases p <;> simp)]
    rfl

theorem Document.summary (doc : Document tree xs) : moduleSyntax tree = summarize xs := by
  cases doc with
  | empty => rfl
  | body a =>
    have eq := a.summary
    cases a <;> exact eq

theorem Assembly.summary (a : Assembly xs entries) : summarize xs = .ok entries := by
  induction a with
  | empty => rfl
  | first h => exact h
  | more nonempty _ item ih =>
    rw [snoc nonempty,ih,add,item]
    rfl

theorem Document.assembly_iff (doc : Document tree xs) :
    moduleSyntax tree = .ok entries ↔ Assembly xs entries :=
  ⟨doc.assemble,fun h => doc.summary.trans h.summary⟩

def Checked (tree : Node) (entries : ModuleSyntax) : Prop :=
  ∃ lex vars, lexicallyDeclaredNames tree = .ok lex ∧ varDeclaredNames tree = .ok vars ∧
    Names entries lex vars

theorem checked_iff :
    ModuleBody.validateNames entries tree = .ok .unit ↔ Checked tree entries := by
  unfold ModuleBody.validateNames Checked
  cases lexicallyDeclaredNames tree with
  | error e => cases e <;> simp [Bind.bind,Except.bind]
  | ok lex =>
    cases varDeclaredNames tree with
    | error e => cases e <;> simp [Bind.bind,Except.bind]
    | ok vars =>
      simp only [Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq,
        ← validNames]
      cases eq : entries.validNames lex vars <;> simp [eq]

/-- The secondary check uses both static names for a named default
declaration, even though the module creates just one binding. -/
theorem default_validated {name : JSString} (ne : name ≠ syntheticDefault)
    (lex : lexicallyDeclaredNames tree = .ok [name,syntheticDefault])
    (vars : varDeclaredNames tree = .ok []) :
    ModuleBody.validateNames (defaultSyntax name) tree = .ok .unit := by
  exact checked_iff.mpr ⟨_,_,lex,vars,(validNames ..).mp (named_default name ne).1⟩

def rejected (tree : Node) (parts : List ScriptBody) :=
  let body := ScriptBody.list parts
  body.freeBreak || body.freeContinue || containsOutsideFunction tree .SuperCall ||
    containsOutsideFunction tree .SuperProperty || containsOutsideFunction tree .NewTarget ||
    !allPrivateIdentifiersValid tree []

def assembleCode (r : Realm) (m : ModuleSyntax) (parts : List ScriptBody) : ModuleBody.Code :=
  let body := ScriptBody.list parts
  ⟨m,(parts.flatMap blockDecls).map IR.BlockDecl.denote,(blockVars body).flatMap IR.VarDecl.names,
    ModuleBody.evaluation r body⟩

def translateItems (r : Realm) (opts : Options) (xs : List Article) :=
  xs.zipIdx.mapM fun (a,i) => a.compile r opts i

structure Translation (r : Realm) (opts : Options) (tree : Node) (xs : List Article)
    (code : ModuleBody.Code) : Prop where
  assembled : Assembly xs code.entries
  labels : validLabelsFor (ModuleBody.cfg r) tree = true
  names : Checked tree code.entries
  bodies : ∃ parts, translateItems r opts xs = .ok parts ∧ rejected tree parts = false ∧
    code = assembleCode r code.entries parts

theorem Translation.compile (ok : Translation r opts tree xs code) (doc : Document tree xs) :
    ModuleBody.compile r tree opts = .ok code := by
  obtain ⟨parts,items,no,eq⟩ := ok.bodies
  have valid := checked_iff.mpr ok.names
  unfold translateItems at items
  unfold rejected at no
  simp only [ModuleBody.compile,doc.assembly_iff.mpr ok.assembled,ok.labels,doc.translate,items,
    valid,Bind.bind,Except.bind,pure,Except.pure,ite_true,no,Bool.false_eq_true,ite_false]
  exact congrArg Except.ok eq.symm

theorem compile_iff (doc : Document tree xs) :
    ModuleBody.compile r tree opts = .ok code ↔ Translation r opts tree xs code := by
  refine ⟨?_,fun ok => ok.compile doc⟩
  intro compiled
  cases stat : moduleSyntax tree with
  | error e => cases e <;> simp only [ModuleBody.compile,stat] at compiled <;> contradiction
  | ok m =>
    cases labels : validLabelsFor (ModuleBody.cfg r) tree with
    | false =>
      simp only [ModuleBody.compile,stat,labels] at compiled
      contradiction
    | true =>
      have eq := doc.translate r opts
      change _ = translateItems r opts xs at eq
      simp only [ModuleBody.compile,stat,labels,ite_true,eq,Bind.bind,Except.bind] at compiled
      cases parts : translateItems r opts xs with
      | error => rw [parts] at compiled; contradiction
      | ok bs =>
        rw [parts] at compiled
        cases names : ModuleBody.validateNames m tree with
        | error => simp only [names] at compiled; contradiction
        | ok u =>
          cases u
          cases no : rejected tree bs with
          | true =>
            unfold rejected at no
            simp only [names,no,ite_true] at compiled
            contradiction
          | false =>
            have rest := no
            unfold rejected at no
            simp only [names,no,Bool.false_eq_true,ite_false] at compiled
            cases compiled
            exact ⟨doc.assemble stat,labels,checked_iff.mp names,bs,parts,rest,rfl⟩

end Ecma262.Runtime.ExportAudit
