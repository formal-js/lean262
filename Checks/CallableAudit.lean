import Ecma262.Runtime.CallableAuditMutation
import Ecma262.Runtime.FunctionLaws
import Checks.Arrow
import Checks.ArgumentAudit

namespace Checks.CallableAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Runtime.Invariants
open Runtime.InvariantAudit
open Checks.Arrow (lp rp arrow params supplemental)
open Runtime.CallableAudit Runtime.InvariantAudit.Inherited
open Checks.CallAudit (dot c)
open Checks.ClassSyntax (MatchNT className)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def del : Token := {text := [100,101,108,101,116,101]}
def self : Token := {Checks.PatternAudit.thisT with leading := [32]}

def selfMember : MatchNT .MemberExpression [self] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [self]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [self] leaving rest
  exact .word (t := self) rfl .done

def memberC : MatchNT .MemberExpression [self,dot,c] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [self,dot,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  exact selfMember (rest := dot :: c :: rest) (.word rfl
    (.token (Checks.ASI.SourceCheck.letter 67 rfl .done) .done))

def rhs : MatchNT .AssignmentExpression [del,self,dot,c] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [del,self,dot,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 13 prefixRule [del,self,dot,c] leaving rest
  refine Derivation.call (part := [del,self,dot,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := del) rfl ?_) rfl .done
  iterate 4 prefixRule [self,dot,c] leaving rest
  exact memberC (rest := rest) .done

/-- A generated grammar witness for () => delete this.C. -/
def src := [lp,rp,arrow,del,self,dot,c]
def actual : Parse {} .ArrowFunction [.on .In] src := by
  refine Derivation.call (part := src) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := params) (ts := [arrow,del,self,dot,c])
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
  · refine Derivation.call (part := params) (ts := [arrow,del,self,dot,c]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .word (t := lp) rfl (.word (t := rp) rfl .done)
  · refine Derivation.call (part := [del,self,dot,c]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl ?_) rfl .done
    refine Derivation.call (part := [del,self,dot,c]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact rhs (rest := []) .done

def tree : Node :=
  match root actual with
  | .production nt ts env [.production a ps ρ _,tok,body] =>
    .production nt ts env [.production a ps ρ [root (supplemental ρ)],tok,body]
  | t => t

theorem valid : Refines {} (root actual) tree := by
  refine .production (.cons ?_ (.cons .unchanged (.cons .unchanged .nil)))
  exact .arrow _ rfl (supplemental _) .unchanged

def slots (scope : EnvId) : FunctionSlots :=
  {sourceText := sourceText src,params := tree.children[0]?.getD tree,
   code := tree.children[2]?.getD tree,strict := true,thisMode := .lexical,
   scope,privateEnv := none,origin := none}


theorem compiles (r : Realm) (scope : EnvId) :
    compileFunction r (slots scope) {} = .ok (code (deletion r className)) := by rfl

theorem concise (scope : EnvId) : Concise (slots scope) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


variable {h f : Heap} {fn it err : ObjectId} {obj : Cell} {r home : Realm}
  {scope id : EnvId} {outer : FunctionEnv} {b : Bool} {args : List Value} {ans : Outcome Value}

def keyC := Key.str className
def accessor (fn : ObjectId) (b : Bool) : Property := ⟨.accessor (some fn) (some fn),true,b⟩

/-- Both the getter and setter are the very arrow being inspected. -/
structure Setup (h : Heap) (fn : ObjectId) (obj : Cell) (scope : EnvId)
    (home : Realm) (outer : FunctionEnv) (b : Bool) : Prop where
  found : h.objects fn = some obj
  tag : obj.flavor = .function (slots scope)
  realm : obj.realm = some home
  active : obj.callable = true
  captured : h.envs scope = some (.function outer)
  bound : outer.thisBinding = .initialized (.object fn)
  own : obj.base.own keyC = some (accessor fn b)
  full : Full h obj.base

theorem Setup.kind (s : Setup h fn obj scope home outer b) : Callable.Kind {} obj :=
  .function s.tag s.active ⟨_,_,s.realm,compiles _ _⟩

def events (h f : Heap) (fn : ObjectId) (b : Bool) (m : Method α) (out : Outcome α) :
    List Invocation :=
  [⟨h,h,normal fn (.own keyC) (some (accessor fn b))⟩,⟨h,f,.answer fn m out⟩,
   ⟨f,f,normal fn (.own keyC) (if b then none else some (accessor fn b))⟩]

def Checked (r : Realm) (h f : Heap) (fn : ObjectId) (b : Bool) (m : Method α) (out : Outcome α) :=
  let trace := events h f fn b m out
  Trace r (ecmaDispatch r) (fun _ => False) h trace f ∧
    Inherited.Result (ecmaDispatch r) initial h trace f

abbrev Post (h : Heap) (home : Realm) (fn : ObjectId) (scope : EnvId)
    (args : List Value) (obj : Cell) (b : Bool) (f : Heap) (out : Outcome Value) :=
  DeleteResult h home fn (slots scope) args fn obj className (accessor fn b) f out

theorem Setup.last (s : Setup h fn obj scope home outer b)
    (post : Post h home fn scope args obj b f ans) :
    ∃ u, f.objects fn = some u ∧ Callable.Kind {} u ∧
      u.base.own keyC = if b then none else some (accessor fn b) := by
  obtain ⟨id,it,last,_,free,_,after,rfl⟩ := post
  let entry := afterSetup h home fn (slots scope) args id it
  have live : entry.objects fn = some obj := setup_fresh free _ _ s.found
  change ∃ u, last.objects fn = some u ∧ Callable.Kind {} u ∧ u.base.own keyC = if b then none else some (accessor fn b)
  cases b with
  | true =>
    obtain ⟨rfl,_⟩ := after
    refine ⟨_,?_,s.kind.update (obj.base.remove (.str className)),?_⟩
    · simp [Heap.set]
    simp [keyC,Ordinary.remove]
  | false =>
    obtain ⟨err,fresh,rfl,_⟩ := after
    exact ⟨_,Callable.Extends.alloc fresh _ _ _ live,s.kind,s.own⟩

theorem Setup.history {m : Method α} {out : Outcome α}
    (s : Setup h fn obj scope home outer b) (post : Post h home fn scope args obj b f ans)
    (access : Access r (ecmaDispatch r) h fn m)
    (run : realized r (ecmaDispatch r) ⟨h,f,.answer fn m out⟩) : Checked r h f fn b m out := by
  have atI : OrdinaryAt (ecmaDispatch r) h fn obj := .of_kind s.found s.kind
  have before := atI.own keyC
  rw [s.own] at before
  obtain ⟨u,live,kind,own⟩ := s.last post
  have atU : OrdinaryAt (ecmaDispatch r) f fn u := .of_kind live kind
  have after := atU.own keyC
  rw [own] at after
  have trace : Trace r (ecmaDispatch r) (fun _ => False) h (events h f fn b m out) f :=
    .cons (step := ⟨h,h,normal fn (.own keyC) (some (accessor fn b))⟩) (.inl ⟨⟨rfl,⟨_,s.found,rfl⟩,Runs.expose_normal _ before.run⟩,True.intro⟩)
      (.cons (.inl run) (.cons (step := ⟨f,f,normal fn (.own keyC) (if b then none else some (accessor fn b))⟩)
        (.inl ⟨⟨rfl,⟨_,live,rfl⟩,Runs.expose_normal _ after.run⟩,True.intro⟩) .nil))
  have targets : Targets {} (· = fn) h := by
    rintro _ rfl
    exact ⟨_,s.found,s.kind,s.full⟩
  refine ⟨trace,(Runtime.CallableAudit.ecma_histories trace ?_ targets).1⟩
  intro step mem
  simp only [events,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact .inl ⟨rfl,True.intro,fun no => (no True.intro).elim⟩
  · exact .inr ⟨rfl,access⟩
  exact .inl ⟨rfl,True.intro,fun no => (no True.intro).elim⟩


private theorem happens {trace : List Invocation} {δ : Dispatch}
    (run : Trace r δ (fun _ => False) h trace f) : ∀ ev ∈ trace, realized r δ ev := by
  induction run with
  | nil => simp
  | cons first _ ih =>
    intro ev mem
    rcases List.mem_cons.mp mem with rfl | more
    · exact first.resolve_right (fun no => no)
    exact ih _ more

theorem Setup.get (s : Setup h fn obj scope home outer b) (recv : Value) :
    Checked r h f fn b (.get keyC recv) ans ↔ Post h home fn scope [] obj b f ans := by
  have path : Path (ecmaDispatch r) h keyC fn (some (accessor fn b)) :=
    .hit (.of_kind s.found s.kind) s.own
  have cb : Callback r (ecmaDispatch r) h fn recv [] :=
    .deletes (concise _) s.found s.active s.tag s.realm (compiles _ _) s.captured s.bound
      s.found s.kind s.own
  have iff' : realized r (ecmaDispatch r) ⟨h,f,.answer fn (.get keyC recv) ans⟩ ↔
      Post h home fn scope [] obj b f ans :=
    (get_iff path cb.active).trans (application_delete (concise _) s.found s.active s.tag
      s.realm (compiles _ _) s.captured s.bound s.found s.kind s.own)
  constructor
  · rintro ⟨tr,_⟩
    exact iff'.mp (happens tr _ (.tail _ (.head _)))
  exact fun post => s.history post (.read path cb) (iff'.mpr post)

theorem Setup.set {result : Outcome Bool} (s : Setup h fn obj scope home outer b) (recv v : Value) :
    Checked r h f fn b (.set keyC v recv) result ↔
      ∃ ans, Post h home fn scope [v] obj b f ans ∧ result = reply ans := by
  have path : Path (ecmaDispatch r) h keyC fn (some (accessor fn b)) :=
    .hit (.of_kind s.found s.kind) s.own
  have cb : Callback r (ecmaDispatch r) h fn recv [v] :=
    .deletes (concise _) s.found s.active s.tag s.realm (compiles _ _) s.captured s.bound
      s.found s.kind s.own
  have iff' : realized r (ecmaDispatch r) ⟨h,f,.answer fn (.set keyC v recv) result⟩ ↔
      ∃ ans, Post h home fn scope [v] obj b f ans ∧ result = reply ans := by
    rw [set_iff path cb.active]
    exact exists_congr fun _ => and_congr_left' (application_delete (concise _) s.found s.active s.tag
      s.realm (compiles _ _) s.captured s.bound s.found s.kind s.own)
  constructor
  · rintro ⟨tr,_⟩
    exact iff'.mp (happens tr _ (.tail _ (.head _)))
  rintro ⟨res,post,eq⟩
  exact s.history post (.write path cb) (iff'.mpr ⟨res,post,eq⟩)


/-- A local test heap, independent of startup. Object 0 is both holder
and callback. Leave addresses 1 and 2 free for the iterator and error. -/
def cell (home : Realm) (b : Bool) : Cell :=
  {base := (Ordinary.create (some home.functionProto)).put keyC (accessor ⟨0⟩ b)
   callable := true,flavor := .function (slots ⟨0⟩),realm := some home}

def enclosing : FunctionEnv :=
  {FunctionEnv.create ⟨0⟩ false ⟨2⟩ none with thisBinding := .initialized (.object ⟨0⟩)}

def heap (home : Realm) (b : Bool) : Heap :=
  {objects := fun i => if i = ⟨0⟩ then some (cell home b) else none
   envs := fun i => if i = ⟨0⟩ then some (.function enclosing) else none}

theorem setup (home : Realm) (b : Bool) :
    Setup (heap home b) ⟨0⟩ (cell home b) ⟨0⟩ home enclosing b := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp [cell,Ordinary.put],?_⟩
  intro k p hit
  simp only [cell,Ordinary.put,Ordinary.create] at hit
  split at hit
  · cases hit
    have ok : callable (heap home b) (some ⟨0⟩) :=
      (callable_some _ _).mpr ⟨cell home b,rfl,rfl⟩
    exact ⟨ok,ok⟩
  contradiction

theorem deleted (r home : Realm) (recv v : Value) :
    (∃ f, Checked r (heap home true) f ⟨0⟩ true (.get keyC recv) (.ok (.boolean true))) ∧
    (∃ f, Checked r (heap home true) f ⟨0⟩ true (.set keyC v recv) (.ok true)) := by
  have ok := setup home true
  constructor
  · exact ⟨_,(ok.get _).mpr ⟨⟨1⟩,⟨1⟩,_,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩⟩
  exact ⟨_,(ok.set _ _).mpr ⟨.ok (.boolean true),⟨⟨1⟩,⟨1⟩,_,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩,rfl⟩⟩

theorem locked (r home : Realm) (recv v : Value) :
    let error := errorCell (home.errorProto (.native .typeError))
    (∃ f, Checked r (heap home false) f ⟨0⟩ false (.get keyC recv) (.error (.thrown (.object ⟨2⟩))) ∧
      f.objects ⟨2⟩ = some error) ∧
    (∃ f, Checked r (heap home false) f ⟨0⟩ false (.set keyC v recv) (.error (.thrown (.object ⟨2⟩))) ∧
      f.objects ⟨2⟩ = some error) := by
  intro error
  have ok := setup home false
  constructor
  · exact ⟨_,(ok.get _).mpr ⟨⟨1⟩,⟨1⟩,_,rfl,rfl,rfl,⟨⟨2⟩,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,(ok.set _ _).mpr ⟨.error (.thrown (.object ⟨2⟩)),
    ⟨⟨1⟩,⟨1⟩,_,rfl,rfl,rfl,⟨⟨2⟩,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

end Checks.CallableAudit
