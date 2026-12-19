module

public import Ecma262.Runtime.SwitchAudit.Lists

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SwitchAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces accepted)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Compute case order from the grammar tree. In the two ambiguous
child counts the first child's symbol distinguishes the default. -/
def Inputs.layout (i : Inputs) (n : Node) (path : Path) : Plan :=
  match n.children with
  | [_,a,_] =>
    if a.symbol = some .DefaultClause then ⟨[],some (i.body a (1::path) 2,[])⟩
    else ⟨i.rows a (1::path),none⟩
  | [_,a,b,_] =>
    if a.symbol = some .DefaultClause then ⟨[],some (i.body a (1::path) 2,i.rows b (2::path))⟩
    else ⟨i.rows a (1::path),some (i.body b (2::path) 2,[])⟩
  | [_,a,d,b,_] => ⟨i.rows a (1::path),some (i.body d (2::path) 2,i.rows b (3::path))⟩
  | _ => ⟨[],none⟩

variable {i : Inputs} {n : Node} {path : Path} {source : Config}

theorem Chain.symbol (ok : Chain source n) : n.symbol = some .CaseClauses := by cases ok <;> rfl

theorem Default.symbol (ok : Default source n) : n.symbol = some .DefaultClause := by cases ok; rfl

theorem assemble_block (tree : Block source n) (ready : Checked i n path) :
    i.trans n path i.tail =
      let p := i.layout n path
      p.check (legacy i.realm i.cfg) p.piece := by
  cases tree with
  | @simple a l right span env before _ _ =>
    cases ready with
    | expr bad | items bad => simp [Node.symbol] at bad
    | node _ ok valid children =>
      cases a with
      | none =>
        have ps : pieces i.realm i.options .CaseBlock
            [.terminal l,.terminal right] path i.cfg i.tail =
            .ok [.word (spelling l),.word (spelling right)] := rfl
        unfold Inputs.trans
        rw [compile_block ok (valid rfl) ps]
        exact block_assembly _ [] none [] (by simp)
      | some a =>
        have front := compile_chain (before a rfl) (children 1 a rfl)
        unfold Inputs.trans compile at front
        have ps : pieces i.realm i.options .CaseBlock
            [.terminal l,a,.terminal right] path i.cfg i.tail =
            .ok [.word (spelling l),.cases (i.rows a (1::path)),.word (spelling right)] := by
          simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
          simp [Tail.child,front]
          rfl
        unfold Inputs.trans
        rw [compile_block ok (valid rfl) ps]
        simp [Inputs.layout,Node.children,(before a rfl).symbol]
        exact block_assembly _ _ none [] (by simp)
  | @fallback a d b l right span env before middle after _ _ =>
    cases ready with
    | expr bad | items bad => simp [Node.symbol] at bad
    | node _ ok valid children =>
      cases a with
      | none =>
        have mid := compile_default middle (children 1 d rfl)
        unfold Inputs.trans compile at mid
        cases b with
        | none =>
          have ps : pieces i.realm i.options .CaseBlock
              [.terminal l,d,.terminal right] path i.cfg i.tail =
              .ok [.word (spelling l),.defaultClause (i.body d (1::path) 2),.word (spelling right)] := by
            simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
            simp [Tail.child,mid]
            rfl
          unfold Inputs.trans
          rw [compile_block ok (valid rfl) ps]
          simp [Inputs.layout,Node.children,middle.symbol]
          exact block_assembly _ [] (some _) [] (by simp)
        | some b =>
          have back := compile_chain (after b rfl) (children 2 b rfl)
          unfold Inputs.trans compile at back
          have ps : pieces i.realm i.options .CaseBlock
              [.terminal l,d,b,.terminal right] path i.cfg i.tail =
              .ok [.word (spelling l),.defaultClause (i.body d (1::path) 2),
                .cases (i.rows b (2::path)),.word (spelling right)] := by
            simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
            simp [Tail.child,mid,back]
            rfl
          unfold Inputs.trans
          rw [compile_block ok (valid rfl) ps]
          simp [Inputs.layout,Node.children,middle.symbol]
          exact block_assembly _ [] (some _) _ (by simp)
      | some a =>
        have front := compile_chain (before a rfl) (children 1 a rfl)
        have mid := compile_default middle (children 2 d rfl)
        unfold Inputs.trans compile at front mid
        cases b with
        | none =>
          have ps : pieces i.realm i.options .CaseBlock
              [.terminal l,a,d,.terminal right] path i.cfg i.tail =
              .ok [.word (spelling l),.cases (i.rows a (1::path)),
                .defaultClause (i.body d (2::path) 2),.word (spelling right)] := by
            simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
            simp [Tail.child,front,mid]
            rfl
          unfold Inputs.trans
          rw [compile_block ok (valid rfl) ps]
          simp [Inputs.layout,Node.children,(before a rfl).symbol]
          exact block_assembly _ _ (some _) [] (by simp)
        | some b =>
          have back := compile_chain (after b rfl) (children 3 b rfl)
          unfold Inputs.trans compile at back
          have ps : pieces i.realm i.options .CaseBlock
              [.terminal l,a,d,b,.terminal right] path i.cfg i.tail =
              .ok [.word (spelling l),.cases (i.rows a (1::path)),
                .defaultClause (i.body d (2::path) 2),.cases (i.rows b (3::path)),
                .word (spelling right)] := by
            simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
            simp [Tail.child,front,mid,back]
            rfl
          unfold Inputs.trans
          rw [compile_block ok (valid rfl) ps]
          simp [Inputs.layout,Node.children]
          exact block_assembly _ _ (some _) _ (by simp)

def Inputs.plan (i : Inputs) (n : Node) (path : Path) : Plan :=
  match n.children with
  | [_,_,_,_,cases] => i.layout cases (4::path)
  | _ => ⟨[],none⟩

private theorem child_error {ts : Stream} {ρ : Env} {ns : List Node}
    (ok : accepted i.realm i.options i.cfg (.production .SwitchStatement ts ρ ns) = .ok ())
    (err : pieces i.realm i.options .SwitchStatement ns path i.cfg i.tail = .error .syntaxError) :
    i.trans (.production .SwitchStatement ts ρ ns) path i.tail = .error .syntaxError := by
  unfold accepted at ok
  conv =>
    lhs; unfold Inputs.trans compile; rw [Node.fold]; delta compileNode; rw [ok]; whnf; arg 2
    change pieces i.realm i.options _ ns path i.cfg i.tail
    rw [err]

theorem compile_switch (tree : Switch source n) (ready : Checked i n path) :
    i.trans n path i.tail =
      let p := i.plan n path
      let leg := legacy i.realm i.cfg
      p.check leg (.body (p.statement (i.expr (2::path)).code leg)) := by
  cases tree with
  | @make test cases kw lp rp span env expr body _ _ _ =>
    cases ready with
    | expr bad | items bad => simp [Node.symbol] at bad
    | node _ ok _ children =>
      let p := i.layout cases (4::path)
      let leg := legacy i.realm i.cfg
      let ns := [Node.terminal kw,.terminal lp,test,.terminal rp,cases]
      have e := (children 2 test rfl).expression expr.symbol
      have b := assemble_block body (children 4 cases rfl)
      change i.trans cases (4::path) i.tail = p.check leg p.piece at b
      change i.trans (.production .SwitchStatement span env ns) path i.tail =
        p.check leg (.body (p.statement (i.expr (2::path)).code leg))
      unfold Inputs.trans compile at e b
      unfold Plan.check at b ⊢
      split
      next yes =>
        rw [ite_eq_left yes] at b
        have ps : pieces i.realm i.options .SwitchStatement ns path i.cfg i.tail =
            .ok [.word (spelling kw),.word (spelling lp),.expr (i.expr (2::path)),
              .word (spelling rp),p.piece] := by
          simp only [ns,pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
          simp [Tail.child,e,b]
          rfl
        exact compile_node (by decide) ok ps
      next no =>
        rw [ite_eq_right no] at b
        apply child_error ok
        simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
        simp [Tail.child,e,b]
        rfl

theorem translated (d : Parse source .SwitchStatement params tokens)
    (ready : Checked i (root d) path) :
    compile i.realm i.options (root d) path i.cfg i.tail =
      let p := i.plan (root d) path
      let leg := legacy i.realm i.cfg
      p.check leg (.body (p.statement (i.expr (2::path)).code leg)) :=
  compile_switch (switch_parse d) ready

end Ecma262.Runtime.SwitchAudit
