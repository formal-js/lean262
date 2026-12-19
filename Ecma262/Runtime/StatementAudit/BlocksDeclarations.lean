module

public import Ecma262.Runtime.StatementAudit.BlocksMetadata
public import Ecma262.Runtime.StatementAudit.Blocks
public import Ecma262.Runtime.ExpressionCoverage.Script
public import Ecma262.Runtime.StatementAudit.BindingPatterns

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Blocks
open Grammar SourceCode ScriptSyntax Declarations
open ExpressionCoverage (valid_script)
open ExpressionCoverage.Script (Supply)
open DeclarationAudit (names lexicalBody Entries)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {c : Config} {n x y : Node} {s : Site}
    {path pos : List Nat} {k : NT} {ts us a b first semi : Stream}
    {ρ σ τ υ : Env} {xs ys : List Node} {items : BindingList} {strict : Bool}
    {kind : Declarations.Kind}

/-- Ordinary variable or lexical declarations have no free jumps and
do not introduce a disposable resource. The same scope evidence serves
both normal blocks and switch clause lists. -/
def NamedPart (r : Realm) (opts : Options) (cfg : Config) (y : Node) (s : Site) :=
  ∃ p : ScriptBody, LoopAudit.compile r opts s.tree s.path cfg s.tail = .ok (.body p) ∧
    Normal y [p] ∧ p.freeBreak = false ∧ p.freeContinue = false ∧ p.usingDecl = false

theorem NamedPart.part (h : NamedPart r opts c y s) : Part r opts c y s := by
  obtain ⟨p,compiled,names,br,ct,_⟩ := h
  exact ⟨p,compiled,names,br,ct⟩

private theorem visit (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (same : Inherit n s.path s.tree) (origin : Origin (base r) s.tree)
    (leaf : s.tree = .production k ts ρ xs) :
    Bindings.Visit r opts n s s.tree s.path := by
  have source : ExpressionCoverage.Input (ExpressionCoverage.script r opts n) k s.tree := by
    refine ⟨?_,valid_script ok found same⟩
    rw [leaf] at origin ⊢
    exact Bindings.retained origin
  exact ⟨found,same,.self,Bindings.patterns_within (y := s.tree) source ⟨_,found⟩
    (BindingPatterns.aligned ok.parsed (.self _))
    (fun _ whereIs => clean.typed whereIs (by decide) (by decide))⟩

theorem variablePart (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (p : Focus (base r) .StatementListItem y pos false s)
    (sym : s.tree.symbol = some .VariableStatement)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (same : Inherit n s.path s.tree) (origin : Origin (base r) s.tree) :
    NamedPart r opts (config r (base r) n) y s := by
  obtain ⟨ts,ρ,xs,leaf⟩ := p.actual sym
  have site := visit ok clean found same origin leaf
  rw [leaf] at origin site
  obtain ⟨first,us,σ,ys,semi,rfl,word,gen⟩ := Bindings.var_shape (Bindings.retained origin)
  obtain ⟨items,entries,scope⟩ := Bindings.compileEntries (v := true) ok gen
    (site.down (i := 1) (by decide) rfl) (by intro h; contradiction)
  refine ⟨ScriptSyntax.variables (scriptIsStrict n) items,?_,?_,rfl,rfl,rfl⟩
  · rw [leaf,p.not_tail rfl]
    exact (DeclarationAudit.compile_var (span := ts) (ρ := ρ) (semi := semi) word entries).2
  · cases p.immediatePath (by decide) leaf
    exact variable_normal scope

theorem lexicalPart (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (p : Focus (base r) .StatementListItem y pos false s)
    (sym : s.tree.symbol = some .LexicalDeclaration)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (same : Inherit n s.path s.tree) (origin : Origin (base r) s.tree)
    (no : StatementErrors.containsUsing s.tree = false)
    (item : ∃ a τ b υ, y = .production .StatementListItem a τ [.production .Declaration b υ [s.tree]]) :
    NamedPart r opts (config r (base r) n) y s := by
  obtain ⟨_,_,_,_,rfl⟩ := item
  obtain ⟨ts,ρ,xs,leaf⟩ := p.actual sym
  have site := visit ok clean found same origin leaf
  rw [leaf] at origin site no
  obtain ⟨kind,x,us,σ,ys,semi,rfl,normal,shape,gen⟩ := Bindings.lexical_shape (Bindings.retained origin) no
  let list := Node.production .BindingList us σ ys
  let decl := Node.production .LexicalDeclaration ts ρ [x,list,.terminal semi]
  have valid : StatementErrors.checkLexical decl = .ok () :=
    site.checked ok (k := .LexicalDeclaration) rfl (by decide)
  obtain ⟨items,entries,_⟩ := Bindings.compileEntries (v := false) ok gen
    (site.down (i := 1) (by decide) rfl) (Bindings.lexical_known shape normal valid)
  have identical : DeclarationAudit.tree kind ts ρ ρ x list semi = decl := by
    cases kind <;> first | rfl | contradiction
  have guard := DeclarationAudit.local_guard (span := ts) (ρ := ρ) (semi := semi) (nested := ρ)
    (r := r) (opts := opts) (cfg := config r (base r) n) shape entries.attributes
  change DeclarationAudit.localCheck _ _ _ (DeclarationAudit.tree kind ts ρ ρ x list semi) = _ at guard
  rw [identical] at guard
  have good : DeclarationAudit.accepted kind items = true := by
    have checked : DeclarationAudit.localCheck r opts (config r (base r) n) decl = .ok () := valid
    rw [checked] at guard
    split at guard <;> first | assumption | contradiction
  have bound := (DeclarationAudit.lexical_names (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) shape entries.attributes).1
  rw [identical] at bound
  refine ⟨lexicalBody (scriptIsStrict n) kind items,?_,?_,rfl,rfl,normal⟩
  · have indexed : Entries r opts (config r (base r) n) (DeclarationAudit.listPath kind s.path)
        false list items := by
      rw [DeclarationAudit.listPath,normal]; exact entries
    have run := DeclarationAudit.compile_lexical (span := ts) (ρ := ρ) (nested := ρ)
      (semi := semi) shape indexed
    rw [good,identical] at run
    rw [leaf,p.not_tail rfl]
    exact run
  · rw [leaf]; exact lexical_normal bound


namespace Resource
open Bindings (Retained Row)
open SourceAgreement.Localization Layouts ASI
open DeclarationAudit (Head disposing productionNT)
variable {nt : NT} {args args' : List Argument}

def Form (c : Config) (nt : NT) (xs : List Node) : Prop :=
  ∃ kind head t env cs semi, nt = productionNT kind ∧
    xs = [head,.production .BindingList t env cs,.terminal semi] ∧
    disposing kind = true ∧ Head kind head ∧
    Retained c .BindingList (.production .BindingList t env cs)

private theorem ordinary (p : Retained c .UsingDeclaration (.production .UsingDeclaration ts ρ xs)) :
    Form c .UsingDeclaration xs := by
  generalize he : Node.production .UsingDeclaration ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    obtain ⟨row,m,fit⟩ := layout rfl lic
    obtain rfl := List.mem_singleton.mp (show row ∈ [_] from m)
    have h : Row c [.word DeclarationAudit.usingWord,
        .call .BindingList [.pass .In,.pass .Yield,.pass .Await,.off .Pattern],.word [59]] xs := by
      cases step with
      | unchanged =>
        rw [LegacyAudit.production] at he
        cases he
        exact Bindings.project fit (unchanged _) _
      | production below =>
        rw [LegacyAudit.production] at he
        cases he
        exact Bindings.project fit below _
      | assignment _ _ context => simp [Supplemental.assignmentContext] at context
    cases h with
    | word w more =>
      cases more with
      | call p rest =>
        cases rest with
        | word _ last => cases last; exact ⟨.resource,_,_,_,_,_,rfl,rfl,rfl,.resource w,p⟩

private theorem unrefined (row : Row c
    [.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead args,
     .call .BindingList args',.word [59]] xs)
    (valid : StatementErrors.checkLexical (.production .AwaitUsingDeclaration ts ρ xs) = .ok ()) :
    False := by
  cases row with
  | call _ more =>
    cases more with
    | call _ rest =>
      cases rest with
      | word _ last => cases last; contradiction

private theorem head_restored (p : Parse c .AwaitUsingDeclarationHead [] ts) (mask : List Bool) :
    Head .asyncResource (restoreSpans mask (Grammar.root p)) := by
  generalize eq : Grammar.root p = x
  have head := DeclarationAudit.refined_head p
  rw [eq] at head
  cases head with
  | asyncResource a u => exact .asyncResource a u

private theorem awaited
    (p : Retained c .AwaitUsingDeclaration (.production .AwaitUsingDeclaration ts ρ xs))
    (valid : StatementErrors.checkLexical (.production .AwaitUsingDeclaration ts ρ xs) = .ok ()) :
    Form c .AwaitUsingDeclaration xs := by
  generalize he : Node.production .AwaitUsingDeclaration ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    obtain ⟨row,m,fit⟩ := layout rfl lic
    change row ∈ [[.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead [.pass .Yield],
      .call .BindingList [.pass .In,.pass .Yield,.on .Await,.off .Pattern],.word [59]]] at m
    obtain rfl := List.mem_singleton.mp m
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at he
      cases he
      exact (unrefined (Bindings.project fit (unchanged _) _) valid).elim
    | production below =>
      rw [LegacyAudit.production] at he
      cases he
      exact (unrefined (Bindings.project fit below _) valid).elim
    | assignment _ _ context => simp [Supplemental.assignmentContext] at context
    | awaitUsing cover _ parse rest =>
      rw [LegacyAudit.production] at he
      cases he
      cases fit with
      | call _ _ more =>
        cases more with
        | call _ list tail =>
          generalize eq : [59] = token at tail
          cases tail with
          | word _ last =>
            cases last
            have retained := Retained.make list rest (mask.drop (Grammar.root parse).span.length)
            cases rest with
            | unchanged | production =>
              rw [LegacyAudit.production] at retained
              simp only [LegacyAudit.restored,LegacyAudit.production]
              exact ⟨.asyncResource,_,_,_,_,_,rfl,rfl,rfl,head_restored parse mask,retained⟩
            | assignment _ _ context => simp [Supplemental.assignmentContext] at context

theorem form (gen : Retained c .LexicalDeclaration (.production .LexicalDeclaration ts ρ xs))
    (valid : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ xs) = .ok ())
    (present : StatementErrors.containsUsing (.production .LexicalDeclaration ts ρ xs) = true) :
    ∃ nt u env ys, xs = [.production nt u env ys] ∧ Form c nt ys := by
  obtain ⟨row,m,h⟩ := Bindings.projected gen (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases h with
    | call _ more =>
      cases more with
      | call _ tail =>
        cases tail with
        | word _ last => cases last; contradiction
  · cases h with
    | call p more => cases more; exact ⟨_,_,_,_,rfl,ordinary p⟩
  · cases h with
    | call p more => cases more; exact ⟨_,_,_,_,rfl,awaited p valid⟩


private theorem known (shape : Head kind x) (present : disposing kind = true)
    (checked : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ
      [DeclarationAudit.inner kind a τ x (.production .BindingList us σ ys) semi]) = .ok ()) :
    Bindings.Known false (.production .BindingList us σ ys) := by
  intro _
  let list := Node.production .BindingList us σ ys
  let decl := DeclarationAudit.inner kind a τ x list semi
  have eq : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ [decl]) = (do
      unless StatementErrors.validLexicalNames (← boundNames list) do throw .syntaxError
      if (← isConstantDeclaration decl) && StatementErrors.missingInitializer list then
        throw .syntaxError) := by
    unfold decl list
    cases shape <;> first | rfl | contradiction
  rw [eq] at checked
  cases bound : boundNames list with
  | ok ns => exact ⟨ns,rfl⟩
  | error => rw [bound] at checked; contradiction

private theorem listSite (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n)
    (sub : Retained (base r) .BindingList (.production .BindingList us σ ys))
    (found : AnnexC.occurrence n path.reverse = some
      (.production .LexicalDeclaration ts ρ [DeclarationAudit.inner kind a τ x (.production .BindingList us σ ys) semi]))
    (modeAt : Inherit n path
      (.production .LexicalDeclaration ts ρ [DeclarationAudit.inner kind a τ x (.production .BindingList us σ ys) semi])) :
    let list := Node.production .BindingList us σ ys
    let index := 1::0::path
    Bindings.Visit r opts n ⟨list,index,false⟩ list index := by
  intro list index
  have loc : AnnexC.occurrence n index.reverse = some list := by
    unfold index
    rw [List.reverse_cons,List.reverse_cons]
    exact occurrence_child (occurrence_child found (i := 0) rfl) rfl
  have same : Inherit n index list := by
    intro outer rest
    unfold index list
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,modeAt]
    cases outer <;> cases kind <;> rfl
  have source : ExpressionCoverage.Input (ExpressionCoverage.script r opts n) .BindingList list :=
    ⟨sub,valid_script ok loc same⟩
  exact ⟨loc,same,.self,Bindings.patterns_within (y := list) (s := ⟨list,index,false⟩) source ⟨_,loc⟩
    (BindingPatterns.aligned ok.parsed (.self _))
    (fun _ here => clean.typed here (by decide) (by decide))⟩

theorem translate (shape : Head kind x) (present : disposing kind = true)
    (entries : Entries r opts cfg (1::0::path) false (.production .BindingList us σ ys) items)
    (checked : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ
      [DeclarationAudit.inner kind a τ x (.production .BindingList us σ ys) semi]) = .ok ()) :
    let decl := Node.production .LexicalDeclaration ts ρ
      [DeclarationAudit.inner kind a τ x (.production .BindingList us σ ys) semi]
    boundNames decl = .ok (names items) ∧
    DeclarationAudit.compile r opts cfg path decl =
      .ok (.body (lexicalBody cfg.strict kind items)) := by
  have guard := DeclarationAudit.check_lexical (span := a) (ρ := τ) (semi := semi)
    shape entries.attributes
  have valid : DeclarationAudit.accepted kind items = true := by
    have good : StatementErrors.checkLexical
        (DeclarationAudit.inner kind a τ x (.production .BindingList us σ ys) semi) = .ok () := by
      cases kind <;> first | contradiction | exact checked
    rw [guard] at good
    split at good <;> first | assumption | contradiction
  have indexed : Entries r opts cfg (DeclarationAudit.listPath kind path) false
      (.production .BindingList us σ ys) items := by
    rw [DeclarationAudit.listPath,present]
    exact entries
  have run := DeclarationAudit.compile_lexical (span := a) (ρ := ρ) (nested := τ)
    (semi := semi) shape indexed
  rw [valid] at run
  have bound := (DeclarationAudit.lexical_names (span := a) (ρ := ρ) (nested := τ)
    (semi := semi) shape entries.attributes).1
  cases kind <;> first | contradiction | exact ⟨bound,run⟩


theorem assembled (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n)
    (gen : Retained (base r) .LexicalDeclaration (.production .LexicalDeclaration ts ρ xs))
    (present : StatementErrors.containsUsing (.production .LexicalDeclaration ts ρ xs) = true)
    (valid : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ xs) = .ok ())
    (found : AnnexC.occurrence n path.reverse = some (.production .LexicalDeclaration ts ρ xs))
    (modeAt : Inherit n path (.production .LexicalDeclaration ts ρ xs)) :
    ∃ kind items, disposing kind = true ∧
      boundNames (.production .LexicalDeclaration ts ρ xs) = .ok (names items) ∧
      DeclarationAudit.compile r opts (config r (base r) n) path (.production .LexicalDeclaration ts ρ xs) =
        .ok (.body (lexicalBody (scriptIsStrict n) kind items)) := by
  obtain ⟨_,a,τ,_,rfl,kind,head,t,env,cs,semi,rfl,rfl,on,shape,sub⟩ := form gen valid present
  have list := listSite (kind := kind) (x := head) (a := a) (τ := τ) ok clean sub found modeAt
  have namesExist := known (a := a) (τ := τ) shape on valid
  obtain ⟨items,entries,_⟩ := Bindings.compileEntries (v := false) ok sub list namesExist
  exact ⟨kind,items,on,translate (a := a) (τ := τ) shape on entries valid⟩

end Resource

/-- A using declaration gives exactly the same lexical names as its
binding list, and marks the enclosing list for disposal. The generated
kind selects synchronous disposal or async disposal with the realm's
wrapped method. -/
theorem resourcePart (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (p : Focus (base r) .StatementListItem y pos false s)
    (sym : s.tree.symbol = some .LexicalDeclaration)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (same : Inherit n s.path s.tree) (origin : Origin (base r) s.tree)
    (present : StatementErrors.containsUsing s.tree = true) :
    ∃ kind items, DeclarationAudit.disposing kind = true ∧
      LoopAudit.compile r opts s.tree s.path (config r (base r) n) s.tail =
        .ok (.body (lexicalBody (scriptIsStrict n) kind items)) ∧
      Normal y [lexicalBody (scriptIsStrict n) kind items] := by
  obtain ⟨_,_,_,_,rfl⟩ := Bindings.lexical_wrapper p sym
  obtain ⟨ts,ρ,xs,leaf⟩ := p.actual sym
  have site := visit ok clean found same origin leaf
  have check := site.checked ok sym (by decide)
  rw [leaf] at origin found same present check
  obtain ⟨kind,items,on,bound,run⟩ := Resource.assembled ok clean (Bindings.retained origin)
    present check found same
  rw [leaf,p.not_tail rfl]
  exact ⟨kind,items,on,run,lexical_normal bound⟩

/-- All generated lexical declarations, including both explicit
resource management productions. -/
theorem allLexical (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (p : Focus (base r) .StatementListItem y pos false s)
    (sym : s.tree.symbol = some .LexicalDeclaration)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (same : Inherit n s.path s.tree) (origin : Origin (base r) s.tree) :
    Part r opts (config r (base r) n) y s := by
  cases direct : StatementErrors.containsUsing s.tree with
  | false => exact (lexicalPart ok clean p sym found same origin direct (Bindings.lexical_wrapper p sym)).part
  | true =>
    obtain ⟨kind,items,_,run,scope⟩ := resourcePart ok clean p sym found same origin direct
    exact ⟨_,run,scope,rfl,rfl⟩

end Ecma262.Runtime.StatementAudit.Blocks
