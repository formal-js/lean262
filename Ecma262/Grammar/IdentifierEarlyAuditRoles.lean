module

public import Ecma262.Grammar.IdentifierEarlyAuditSpelling

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.IdentifierEarlyAudit
open IdentifierNames TokenAudit TokenAudit.EscapedName
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {c : Config} {nt : NT} {ρ : Env} {b : Bool}
  {src xs ys ps qs part tail : Source} {p : CodePoint} {t : Token}

def Contributes (n : Node) (ps : Source) : Prop :=
  ∀ qs, identifierCodePoints n = some qs ↔ qs = ps ∧ Allowed ps

private theorem terminal (role : nt ∈ roles) (ts : Stream)
    (spell : t.text.map Fin.val = yieldWord ∨ t.text.map Fin.val = awaitWord) :
    Reading t.text [] t.text ∧
    Contributes (.production nt [t] ρ [.terminal ts]) t.text := by
  have ok : Allowed t.text := by
    apply allowed
    rcases spell with word|word <;> rw [word] <;> left <;> decide
  have raw : 92 ∉ t.text.map Fin.val := by
    rcases spell with word|word <;> rw [word] <;> decide
  have read (xs : Source) (no : 92 ∉ xs.map Fin.val) :
      Reading xs [] xs ∧ (xs.map Fin.val).mapM asPoint = some xs := by
    induction xs with
    | nil => exact ⟨.stop,rfl⟩
    | cons x xs ih =>
      have diff : x ≠ 92 := by rintro rfl; exact no (.head _)
      obtain ⟨later,back⟩ := ih (fun h => no (.tail _ h))
      have yes : asPoint x.val = some x := dite_eq_left x.isLt
      exact ⟨.more (by rw [next,ite_eq_right diff]) later,by simp [yes,back]⟩
  obtain ⟨reading,pts⟩ := read _ raw
  refine ⟨reading,fun qs => ?_⟩
  rw [and_iff_left ok]
  simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
  rcases role with rfl|rfl|rfl <;>
    change (spelling [t]).mapM asPoint = some qs ↔ _ <;>
    simp [spelling,pts,eq_comm]

private theorem named (role : nt ∈ roles) (d : Parse c .IdentifierName [] (input t.text)) :
    ∃ ps, Reading t.text [] ps ∧ Contributes
      (.production nt [t] ρ [.production .Identifier [t] (fun _ => false)
        [.token .IdentifierName t d.forest]]) ps := by
  obtain ⟨ps,dec⟩ := decoded d
  have forest : d.forest = [root d] := by
    generalize input t.text = tokens at d
    cases d with
    | call _ _ _ _ last => cases last; simp only [root,Derivation.forest,List.append_nil]
  refine ⟨ps,spelling_of d dec,fun qs => ?_⟩
  rw [forest,←dec.result]
  have unwrap (v : Option Source) :
      (do return (← [show Option Source from
        (do return (← [v].mapM id).flatten)].mapM id).flatten : Option Source) = v := by
    cases v <;> simp
  rw [←token_points t (root d)]
  conv => rhs; lhs; rw [←unwrap (identifierCodePoints (.token .IdentifierName t [root d]))]
  simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
  rcases role with rfl|rfl|rfl <;> rfl

private theorem alternative {r : Rule} {ts : Stream} {args : List Argument}
    (role : nt ∈ roles) (row : r ∈ productions c nt)
    (d : Derivation c (productions c) (bindArgs c (fun _ => false) args) r.rhs ts [])
    (shape : ts = [t]) :
    ∃ ps, Reading t.text [] ps ∧
      Contributes (.production nt [t] (bindArgs c (fun _ => false) args) d.forest) ps := by
  have table : productions c nt = [branch .Identifier, contextual nt .Yield yieldWord,
      contextual nt .Await awaitWord] := by
    simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
    rcases role with rfl|rfl|rfl <;> rfl
  rw [table] at row
  simp only [List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl|rfl|rfl
  · cases d with
    | call member _ sub _ last =>
      cases last
      cases List.mem_singleton.mp (show _ ∈ rulesIdentifier from member)
      rw [List.append_nil] at shape
      subst_vars
      cases sub with
      | token name last =>
        cases last
        exact named role name
  · cases d with
    | word yes last =>
      cases last
      cases shape
      exact ⟨_,terminal role _ (.inl yes)⟩
  · cases d with
    | word yes last =>
      cases last
      cases shape
      exact ⟨_,terminal role _ (.inr yes)⟩

variable {args : List Argument} {n : Node} {children : List Node}
  {strict goal json : Bool}

/-- Invert the *given* parse, including the contextual word alternatives
where no IdentifierName lexical child is present. -/
theorem inversion (role : nt ∈ roles) (d : Parse c nt args [t]) :
    ∃ children ps, root d = .production nt [t] (bindArgs c (fun _ => false) args) children ∧
      Reading t.text [] ps ∧ Contributes (root d) ps := by
  generalize eq : [t] = ts at d
  cases d with
  | call row _ sub _ last =>
    cases last
    obtain ⟨ps,read,good⟩ := alternative role row sub eq.symm
    simp only [root,←eq]
    exact ⟨_,_,rfl,read,good⟩

theorem qualified (role : nt ∈ roles)
    (dec : Contributes (.production nt [t] ρ children) ps) :
    ExpressionErrors.checkPrimary strict goal json (.production nt [t] ρ children) = .ok () ↔
      Allowed ps ∧ Permitted nt ρ strict goal (ps.map Fin.val) ∧
        (ps.flatMap UTF16.encode).length < 2^53 := by
  by_cases ok : Allowed ps
  · rw [and_iff_right ok]
    exact primary role ((dec _).mpr ⟨rfl,ok⟩)
  · have points : identifierCodePoints (.production nt [t] ρ children) = none := by
      cases h : identifierCodePoints _ with
      | none => rfl
      | some xs => exact (ok ((dec _).mp h).2).elim
    rw [iff_false_intro ok,false_and,iff_false]
    simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
    rcases role with rfl|rfl|rfl <;>
      simp only [ExpressionErrors.checkPrimary,validIdentifier,points] <;> intro bad <;> contradiction

/-- The result depends only on the decoded word, the grammar role,
the inherited flags, strictness and the syntactic goal. -/
theorem check (role : nt ∈ roles) (d : Parse c nt args [t]) (read : Reading t.text [] ps) :
    ExpressionErrors.checkPrimary strict goal json (root d) = .ok () ↔
      Allowed ps ∧ Permitted nt (bindArgs c (fun _ => false) args) strict goal (ps.map Fin.val) ∧
        (ps.flatMap UTF16.encode).length < 2^53 := by
  obtain ⟨xs,qs,eq,other,dec⟩ := inversion role d
  cases read.unique other
  rw [eq] at dec ⊢
  exact qualified role dec

/-- A raw spelling and its escaped counterpart may differ in grammatical
availability (notably yield and await). Once both parse in the same role
and environment, they pass precisely the same identifier early errors. -/
theorem equivalent {c' : Config} {u : Token}
    (role : nt ∈ roles) (d : Parse c nt args [t]) (e : Parse c' nt args [u])
    (left : Reading t.text [] ps) (right : Reading u.text [] ps) :
    ExpressionErrors.checkPrimary strict goal json (root d) = .ok () ↔
    ExpressionErrors.checkPrimary strict goal json (root e) = .ok () := by
  rw [check role d left,check role e right]
  rfl

private theorem primary_result (role : nt ∈ roles) (env : Env) (kids : List Node) (t : Token)
    (strict goal json : Bool) :
    let n := Node.production nt [t] env kids
    ExpressionErrors.checkPrimary strict goal json n =
      if validIdentifier strict goal n then
        if (identifierStringValue n).isSome then .ok () else .error .stringLimit
      else .error .syntaxError := by
  simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
  rcases role with rfl|rfl|rfl <;> simp only [ExpressionErrors.checkPrimary] <;>
    split <;> first | rfl | (split <;> rfl)

/-- Error classification matters for long names. A forbidden spelling or
bad escape gets a syntax error even if constructing the value would exceed
the size bound. The bound counts UTF-16 units, not source characters. -/
theorem exact_result (role : nt ∈ roles) (d : Parse c nt args [t]) (read : Reading t.text [] ps)
    (strict goal json : Bool) :
    let result := ExpressionErrors.checkPrimary strict goal json (root d)
    let valid := Allowed ps ∧ Permitted nt (bindArgs c (fun _ => false) args) strict goal (ps.map Fin.val)
    (result = .error .syntaxError ↔ ¬valid) ∧
    (result = .error .stringLimit ↔ valid ∧ 2^53 ≤ (ps.flatMap UTF16.encode).length) ∧
    (result = .ok () ↔ valid ∧ (ps.flatMap UTF16.encode).length < 2^53) := by
  dsimp only
  obtain ⟨xs,_,eq,other,dec⟩ := inversion role d
  cases read.unique other
  rw [eq] at dec ⊢
  rw [primary_result role]
  by_cases ok : Allowed ps
  · have points := (dec _).mpr ⟨rfl,ok⟩
    rw [and_iff_right ok,← valid_iff points]
    simp [identifierStringValue,points,fromUnits]
    split <;> simp_all <;> split <;> simp_all <;> omega
  · have points : identifierCodePoints (.production nt [t] (bindArgs c (fun _ => false) args) xs) = none := by
      cases h : identifierCodePoints _ with
      | none => rfl
      | some xs => exact (ok ((dec _).mp h).2).elim
    simp [validIdentifier,points,ok]

/-- Decoded aliases behave identically as references and labels. The
additional strict-mode ban on eval and arguments belongs to bindings. -/
theorem cross_role {u v : Token}
    (reference : Parse c .IdentifierReference args [t])
    (label : Parse c .LabelIdentifier args [u])
    (binding : Parse c .BindingIdentifier args [v])
    (rd : Reading t.text [] ps) (ld : Reading u.text [] ps) (bd : Reading v.text [] ps) :
    (ExpressionErrors.checkPrimary strict goal json (root label) = .ok () ↔
      ExpressionErrors.checkPrimary strict goal json (root reference) = .ok ()) ∧
    (ExpressionErrors.checkPrimary strict goal json (root binding) = .ok () ↔
      ExpressionErrors.checkPrimary strict goal json (root reference) = .ok () ∧
      (strict → ps.map Fin.val ∉ bindingWords)) := by
  rw [check (by decide) reference rd,check (by decide) label ld,check (by decide) binding bd]
  simp [Permitted]
  grind

theorem read_value {s : JSString} (role : nt ∈ roles) (d : Parse c nt args [t])
    (read : Reading t.text [] ps) (found : identifierStringValue (root d) = some s) :
    Allowed ps ∧ s.val = ps.flatMap UTF16.encode := by
  obtain ⟨_,_,_,other,dec⟩ := inversion role d
  cases read.unique other
  cases h : identifierCodePoints (root d) with
  | none => simp [identifierStringValue,h] at found
  | some points =>
    obtain ⟨rfl,allowed⟩ := (dec _).mp h
    exact ⟨allowed,(string_iff h).mp found⟩

/-- Escape aliases compare equal in parameter uniqueness and label
matching iff their exact sequences of decoded code points are equal. -/
theorem match_names {c' : Config} {nt' : NT} {args' : List Argument} {u : Token}
    {s v : JSString} (role : nt ∈ roles) (role' : nt' ∈ roles)
    (left : Parse c nt args [t]) (right : Parse c' nt' args' [u])
    (raw : Reading t.text [] ps) (raw' : Reading u.text [] qs)
    (a : identifierStringValue (root left) = some s)
    (b : identifierStringValue (root right) = some v) : s = v ↔ ps = qs := by
  obtain ⟨ok,l⟩ := read_value role left raw a
  obtain ⟨ok',r⟩ := read_value role' right raw' b
  rw [Subtype.ext_iff,l,r,same_units ok ok']

end Ecma262.Grammar.IdentifierEarlyAudit
