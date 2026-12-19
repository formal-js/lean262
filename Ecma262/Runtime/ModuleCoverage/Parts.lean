module

public import Ecma262.Runtime.ModuleCoverage.Static

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage
open Grammar SourceCode ScriptSyntax ExportAudit

variable {r : Realm} {opts : Options} {n : Node} {src : Source} {xs : List Article}

def statement (r : Realm) (opts : Options) (i : Nat) (x : Node) : Prop :=
  ∃ b, translateBody r (ModuleBody.cfg r) opts x [i] = .ok (.body b) ∧ Good b

/-- Only executable children need translation results. Import and
re-export records have no such children. -/
def Ready (r : Realm) (opts : Options) (i : Nat) : Article → Prop
  | .ordinary x =>
      (∃ us σ ys, x = .production .StatementListItem us σ ys) ∧ statement r opts i x
  | .imported _ | .exported _ (.fromModule ..) | .exported _ (.localList ..) => True
  | .exported _ (.direct d) | .exported _ (.defaultDeclaration d) => statement r opts i d
  | .exported _ (.defaultExpression x) =>
    ∃ e, translateBody r (ModuleBody.cfg r) opts x [i] = .ok (.expr e)

theorem single (ok : Ready r opts i a) :
    ∃ b, a.compile r opts i = .ok b ∧ Good b := by
  cases a with
  | imported => exact ⟨_,rfl,rfl,rfl⟩
  | ordinary n =>
    obtain ⟨⟨us,σ,ys,rfl⟩,b,translated,closed⟩ := ok
    refine ⟨b,?_,closed⟩
    simp only [Article.compile,ModuleBody.item,translated]
    rfl
  | exported n form =>
    cases form with
    | fromModule | localList => exact ⟨_,rfl,rfl,rfl⟩
    | direct | defaultDeclaration =>
      obtain ⟨b,translated,closed⟩ := ok
      exact ⟨b,by simp only [Article.compile,translate,translated];rfl,closed⟩
    | defaultExpression =>
      obtain ⟨e,translated⟩ := ok
      exact ⟨expressionBody e,by simp only [Article.compile,translate,translated];rfl,rfl,rfl⟩

def Every (r : Realm) (opts : Options) (xs : List Article) (start : Nat) :=
  ∀ a i, (a,i) ∈ xs.zipIdx start → Ready r opts i a

theorem ordered (ok : Every r opts xs start) :
    ∃ bs, ((xs.zipIdx start).mapM fun (a,i) => a.compile r opts i) = .ok bs ∧
      ∀ b ∈ bs, Good b := by
  induction xs generalizing start with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a xs ih =>
    unfold Every at ok
    rw [List.zipIdx_cons] at ok
    obtain ⟨b,front,good⟩ := single (ok a start (.head _))
    obtain ⟨bs,back,all⟩ := ih (start := start+1) fun x j m => ok x j (.tail _ m)
    refine ⟨b::bs,?_,List.forall_mem_cons.mpr ⟨good,all⟩⟩
    rw [List.zipIdx_cons,List.mapM_cons]
    simp only [front,back]
    rfl

def localSupport (r : Realm) (opts : Options) (n : Node) :=
  ∀ xs, Document n xs → Every r opts xs 0

theorem translation (ok : Accepted .module (sourceFeatures r opts) src n)
    (each : localSupport r opts n) : ∃ code, ModuleBody.compile r n opts = .ok code := by
  obtain ⟨xs,doc⟩ := module_text ok.parsed
  obtain ⟨bs,compiled,clean⟩ := ordered (each xs doc)
  obtain ⟨_,_,translated⟩ := assemble ok doc compiled clean
  exact ⟨_,translated⟩

end Ecma262.Runtime.ModuleCoverage
