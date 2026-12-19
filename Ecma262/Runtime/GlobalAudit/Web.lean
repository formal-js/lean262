module

public import Ecma262.Runtime.GlobalAudit.Stages

@[expose] public section

namespace Ecma262.Runtime.GlobalAudit

abbrev Paths := List (List Nat)
abbrev WebState := Option Unit × List JSString × Paths

def webStep (env : EnvId) (site : Grammar.LegacyFunctions.Site) (s : WebState) :
    Program (ForInStep WebState) := do
  let (ns,paths) := s.2
  let .global g ← readEnv env | return .done (some (← required none),ns,paths)
  unless hasLexicalDeclaration g site.name do
    if ← canDeclareGlobalVar g site.name then
      if ns.contains site.name then return .yield (none,ns,paths ++ [site.path])
      createGlobalVarBinding g site.name false
      return .yield (none,ns ++ [site.name],paths ++ [site.path])
  return .yield (none,ns,paths)

def traverse (env : EnvId) (xs : Sites) (ns : List JSString) (paths : Paths) : Program Unit := do
  let (done,_,active) ← forIn xs (none,ns,paths) (webStep env)
  match done with
  | some u => return u
  | none => LegacyFunctions.activate active

theorem global_web (env : EnvId) (ns : List JSString) (sites : Sites) :
    LegacyFunctions.globalInstantiation env ns sites =
      if sites.isEmpty then .done () else traverse env sites ns [] := by
  unfold LegacyFunctions.globalInstantiation traverse
  split
  · rfl
  · simp only [Bind.bind,pure]
    congr 1
    · funext st; rcases st with ⟨_|u,ns,ps⟩ <;> rfl

/-- Web compatibility still calls CanDeclareGlobalVar at *every*
unshadowed occurrence. An earlier declaration suppresses creation,
but never suppresses this site's activation. -/
def web (env : EnvId) : Sites → List JSString → Paths → Program Unit
  | [],_,paths => LegacyFunctions.activate paths
  | site::rest,ns,paths => do
    let .global g ← readEnv env | required none
    if hasLexicalDeclaration g site.name then return ← web env rest ns paths
    unless ← canDeclareGlobalVar g site.name do return ← web env rest ns paths
    if ns.contains site.name then return ← web env rest ns (paths ++ [site.path])
    createGlobalVarBinding g site.name false
    web env rest (ns ++ [site.name]) (paths ++ [site.path])

theorem right_unit (p : Program α) : Program.bind p Program.done = p := Program.bind_done p

theorem traverse_eq (env : EnvId) (xs : Sites) (ns : List JSString) (paths : Paths) :
    traverse env xs ns paths = web env xs ns paths := by
  induction xs generalizing ns paths with
  | nil => rfl
  | cons site xs ih =>
    rw [web]
    simp only [traverse,List.forIn_cons,webStep,Bind.bind,pure,Program.bind_assoc]
    congr 1; funext e
    cases e <;> simp only [Program.bind_assoc,done_bind,right_unit] <;> try rfl
    split
    · exact ih _ _
    · rw [Program.bind_assoc]; congr 1; funext can
      cases can
      · exact ih _ _
      · simp only [ite_true]
        split
        · exact ih _ _
        · rw [Program.bind_assoc]
          congr 1; funext u; exact ih _ _

theorem web_perm (env : EnvId) (xs : Sites) {ns ms : List JSString}
    (same : ns.Perm ms) (paths : Paths) : web env xs ns paths = web env xs ms paths := by
  induction xs generalizing ns ms paths with
  | nil => rfl
  | cons site xs ih =>
    rw [web,web]
    simp only [same.contains_eq,ih same,ih (same.append_right [site.name])]

def annex (env : EnvId) (ns : List JSString) (sites : Sites) : Program Unit :=
  if sites.isEmpty then .done () else web env sites ns []

theorem annex_eq (env : EnvId) (ds : List VarScoped) (vs : List JSString) (sites : Sites) :
    LegacyFunctions.globalInstantiation env (names (winners ds) ++ vs) sites =
      annex env (names (winners ds).reverse ++ vs) sites := by
  rw [global_web,traverse_eq,annex]
  simp only [names,List.map_reverse]
  split
  · rfl
  exact web_perm _ _ ((List.reverse_perm _).symm.append_right _) _

end Ecma262.Runtime.GlobalAudit
