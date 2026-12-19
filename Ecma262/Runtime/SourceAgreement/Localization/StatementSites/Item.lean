module

public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites.Iteration

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites
open Grammar Layouts

def Separation :=
  ∀ {c env env' ts rest xs ys},
    Licensed c .ExpressionStatement env ts rest xs →
    Licensed c .LexicalDeclaration env' ts rest ys →
    env .Await = env' .Await → env .Yield = env' .Yield → False

def itemTags := [NT.Statement,.Declaration]
def args (nt : NT) := if nt == .Statement then yAr else Holes.args

theorem disjoint (sep : Separation)
    (p : Licensed c .Statement (bindArgs c env yAr) ts rest xs)
    (q : Licensed c .Declaration (bindArgs c env Holes.args) ts rest ys) : False := by
  obtain ⟨⟨_,expr⟩,_,lex⟩ := Dispatch.overlap p q
  exact sep expr lex rfl rfl

theorem itemOf (sep : Separation) : Stable .StatementListItem := by
  intro _ env _ _ _ _ p q
  obtain ⟨_,m,_,rfl,h⟩ := Dispatch.child (names := itemTags) (args := args) p rfl rfl
  obtain ⟨_,k,_,rfl,g⟩ := Dispatch.child (names := itemTags) (args := args) q rfl rfl
  simp only [itemTags,List.mem_cons,List.not_mem_nil,or_false] at m k
  rcases m with rfl|rfl <;> rcases k with rfl|rfl
  · exact ⟨rfl,rfl⟩
  · exact (disjoint sep (env := env) h g).elim
  · exact (disjoint sep (env := env) g h).elim
  · exact ⟨rfl,rfl⟩

theorem itemSafeOf (sep : Separation) (c : Config) (n m d : Nat) :
    Residual.Safe c n m d .StatementListItem :=
  unarySafe (names := itemTags) (args := args) rfl (itemOf sep)

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites
