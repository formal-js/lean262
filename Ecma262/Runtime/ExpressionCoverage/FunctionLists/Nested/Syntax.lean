module

public import Ecma262.Runtime.ExpressionCoverage.StaticSeries
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
open Grammar SourceCode AnnexC StrictMode ScriptSyntax LoopAudit
open StatementAudit
open LegacyAudit (Pass)
open Flow (Aligned AtMode outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {ctx : Context} {x y n root : Node} {f : ParameterAudit.Frame} {path : List Nat}
  {entry : Entry} {src : Source} {d : Hoistable.Form}

def itemTag (x : Node) := x.symbol == some .StatementListItem

def header : Node → Bool
  | node@(.production k _ ρ xs) =>
    Hoistable.kinds.contains k && !ρ .Default && (boundNames node).isOk &&
      xs.reverse[1]?.any (body itemTag)
  | _ => false

def declaration : Node → Bool
  | .production .StatementListItem _ _ [.production .Declaration _ _
      [.production .HoistableDeclaration _ _ [leaf]]] => header leaf
  | _ => false

def localClass : Node → Bool
  | .production .StatementListItem _ _ [.production .Declaration _ _
      [.production .ClassDeclaration _ _ [.terminal _,name@(.production .BindingIdentifier ..),
        .production .ClassTail ..]]] => (boundNames name).isOk
  | _ => false

def blockItems (test : Node → Bool) : Node → Bool
  | .production .ClassStaticBlock _ _ [.terminal _,.terminal _,
      .production .ClassStaticBlockBody _ _ [.production .ClassStaticBlockStatementList _ _ [list]],
      .terminal _] => items test list
  | _ => false

def memberCheck (x : Node) : Bool :=
  match x.symbol with
  | some .MethodDefinition => (Grammar.Classes.definition x).children.reverse[1]?.any (body itemTag)
  | some .ClassStaticBlock => StaticSeries.simple x || blockItems itemTag x
  | _ => true

def chain : Node → Bool
  | .production .Statement _ _ [.production .LabelledStatement _ _
      [.production .LabelIdentifier ..,.terminal sep,.production .LabelledItem _ _
        [fn@(.production .FunctionDeclaration ..)]]] => spelling sep == [58] && header fn
  | .production .Statement _ _ [.production .LabelledStatement _ _
      [.production .LabelIdentifier ..,.terminal sep,.production .LabelledItem _ _
        [stmt@(.production .Statement ..)]]] => spelling sep == [58] && chain stmt
  | _ => false

def labelled : Node → Bool
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] => chain stmt
  | _ => false

def special (x : Node) := declaration x || localClass x || labelled x

def eligible (x : Node) : Bool :=
  if x.symbol == some .FunctionDeclaration then header x
  else if x.symbol == some .Statement then chain x else special x

theorem inList {x : Node} (tag : x.symbol = some .StatementListItem) (yes : eligible x = true) :
    special x = true := by simpa [eligible,tag] using yes

def statement : Node → Bool
  | .production .StatementListItem _ _ [s@(.production .Statement ..)] =>
    Flow.treeUsing eligible true false s
  | _ => false

/-- The first component checks a body as before, with the extra case of
a statement containing declarations in its blocks. The second keeps a
separate obligation for every such declaration. In particular a nested
function introduces its own body and label checks. -/
def scan (x : Node) : Bool × Bool := x.fold fun node children =>
  let ok := children.all Prod.fst
  let all := children.all Prod.snd
  (if itemTag node then Flow.extended node || ((special node && ok) || (statement node && all))
   else memberCheck node && ok,
   (!eligible node || ok) && all)

def walk (x : Node) := (scan x).1
def checked (x : Node) := (scan x).2

def accepts (x : Node) := Flow.extended x ||
  ((special x && x.children.all walk) || (statement x && x.children.all checked))

theorem equation (x : Node) : walk x =
    if itemTag x then accepts x else memberCheck x && x.children.all walk := by
  cases x <;> simp [walk,scan,accepts,Node.fold,Supplemental.fold_children,Node.children,
    List.all_map,Function.comp_def] <;> rfl

theorem checked_eq (x : Node) : checked x =
    ((!eligible x || x.children.all walk) && x.children.all checked) := by
  cases x <;> simp [checked,scan,Node.fold,Supplemental.fold_children,Node.children,
    List.all_map,Function.comp_def] <;> rfl

theorem at_decl (loc : Within root y) (h : checked root = true) (add : eligible y = true) :
    y.children.all walk = true := by
  obtain ⟨path,pos⟩ := loc
  induction path generalizing root with
  | nil =>
    cases pos
    rw [checked_eq] at h
    simpa [add] using (Bool.and_eq_true_iff.mp h).1
  | cons i path ih =>
    cases entry : root.children[i]? <;> simp [occurrence,entry] at pos
    rw [checked_eq] at h
    exact ih (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (List.mem_of_getElem? entry)) pos

theorem sub {ts : Stream} {ρ : Env} {k : NT} {xs : List Node}
    (h : walk (.production k ts ρ xs) = true)
    (tag : k ≠ .StatementListItem) (mem : y ∈ xs) : walk y = true := by
  have no : ¬itemTag (.production k ts ρ xs) = true := fun yes => tag (Option.some.inj (beq_iff_eq.mp yes))
  rw [equation,ite_eq_right no] at h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y mem

theorem lift_items (h : walk x = true) (ok : items itemTag x = true) :
    items accepts x = true := by
  fun_induction items itemTag x
  · have last := sub h (by decide) (.head _)
    rw [equation,ite_eq_left ok] at last
    rw [items]; exact last
  · rename_i ih
    obtain ⟨previous,yes⟩ := Bool.and_eq_true_iff.mp ok
    have last := sub h (by decide) (.tail _ (.head _))
    rw [equation,ite_eq_left yes] at last
    rw [items,ih (sub h (by decide) (.head _)) previous,last]; rfl
  · contradiction

private theorem lift_ordinary (h : walk x = true) (yes : ordinary itemTag x = true) :
    ordinary accepts x = true := by
  unfold ordinary at yes
  split at yes
  · rfl
  · exact lift_items (sub (sub h (by decide) (.head _)) (by decide) (.head _)) yes
  · contradiction

theorem lift_body (h : walk x = true) (yes : body itemTag x = true) :
    body accepts x = true := by
  unfold body at yes ⊢
  split at yes
  all_goals first | exact lift_ordinary h yes | exact lift_ordinary (sub h (by decide) (.head _)) yes

theorem header_form (d : Hoistable.Form) (ok : header d.node = true) (h : walk d.node = true) :
    Pass (boundNames d.node) ∧ body accepts d.body = true := by
  have eq : header d.node = (Hoistable.kinds.contains d.kind && !d.env .Default &&
      (boundNames d.node).isOk && body itemTag d.body) := by
    unfold Hoistable.Form.node Hoistable.Form.args
    cases d.async <;> cases d.generator <;> rfl
  rw [eq] at ok
  obtain ⟨lhs,shape⟩ := Bool.and_eq_true_iff.mp ok
  have test := (Bool.and_eq_true_iff.mp lhs).2
  refine ⟨?_,lift_body (sub h ?_ (FunctionBody.Declaration.member d)) shape⟩
  · cases names : boundNames d.node <;> rw [names] at test
    · contradiction
    · exact ⟨_,rfl⟩
  · unfold Hoistable.Form.kind Hoistable.goal
    cases d.async <;> cases d.generator <;> decide

theorem included_items (yes : items Flow.extended x = true) : items accepts x = true := by
  fun_induction items Flow.extended x
  · rw [items]; exact Bool.or_eq_true_iff.mpr (.inl yes)
  · rename_i ih
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    rw [items,ih left]
    exact Bool.or_eq_true_iff.mpr (.inl right)
  · contradiction

theorem included (old : body active.accepts x = true) : body accepts x = true := by
  have keep {x : Node} (yes : ordinary Flow.extended x = true) : ordinary accepts x = true := by
    unfold ordinary at yes
    split at yes <;> first | contradiction | rfl | exact included_items yes
  have yes := Flow.included old
  unfold body at yes ⊢
  split at yes <;> exact keep yes

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
