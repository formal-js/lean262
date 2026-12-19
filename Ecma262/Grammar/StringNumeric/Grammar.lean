module

public import Ecma262.Grammar.StringNumeric

@[expose] public section

namespace Ecma262.Grammar.StringNumeric

abbrev off : Env := fun _ => false

/-- All runtime grammar parameters are disabled, including Sep.
A rule requiring any parameter to be enabled cannot fire. -/
def Active (r : Rule) := ∀ p b, (p,b) ∈ r.conditions → off p = b

def Disabled (args : List Argument) := bindArgs {} off args = off

theorem no_args : Disabled [] := by
  funext p
  simp [bindArgs,off]

theorem no_sep : Disabled [.off .Sep] := by
  funext p
  cases p <;> rfl

theorem pass_sep : Disabled [.pass .Sep] := by
  funext p
  cases p <;> rfl

def Observed (atoms : List Atom) (nodes : List Node) : Prop :=
  ∃ start finish, ∃ d : Derivation {} (productions {}) off atoms start finish, d.forest = nodes

def treeOf (nt : NT) (nodes : List Node) : Node :=
  .production nt (nodes.flatMap Node.span) off nodes

def Child (nt : NT) (node : Node) : Prop :=
  ∃ r ∈ productions {} nt, Active r ∧
    ∃ nodes, node = treeOf nt nodes ∧ Observed r.rhs nodes

theorem Observed.done (ob : Observed [] nodes) : nodes = [] := by
  obtain ⟨_,_,d,rfl⟩ := ob
  cases d
  rfl

theorem Observed.ofEnv (eq : ρ = off) (sub : Derivation {} (productions {}) ρ atoms ts rest) :
    Observed atoms sub.forest := by
  subst ρ
  exact ⟨_,_,sub,rfl⟩

theorem Observed.call (ob : Observed (.call nt args :: rest) nodes) (disabled : Disabled args) :
    ∃ child tail, nodes = child :: tail ∧ Child nt child ∧ Observed rest tail := by
  obtain ⟨_,_,d,rfl⟩ := ob
  cases d with
  | call rule enabled sub checked next =>
    have span : sub.forest.flatMap Node.span = _ := List.append_cancel_right sub.forest_span
    refine ⟨_,_,rfl,⟨_,rule,?_,sub.forest,?_,?_⟩,⟨_,_,next,rfl⟩⟩
    · unfold Active
      unfold Disabled at disabled
      rwa [disabled] at enabled
    · unfold treeOf
      unfold Disabled at disabled
      rw [span]
      exact congrArg (fun env => Node.production nt _ env sub.forest) disabled
    · exact Observed.ofEnv disabled sub

theorem Observed.only (ob : Observed [.call nt args] nodes) (disabled : Disabled args) :
    ∃ child, nodes = [child] ∧ Child nt child := by
  obtain ⟨child,tail,rfl,ok,done⟩ := ob.call disabled
  exact ⟨_,by rw [done.done],ok⟩

theorem Observed.opt (ob : Observed (.opt atom :: rest) nodes) :
    Observed rest nodes ∨ Observed (atom :: rest) nodes := by
  obtain ⟨_,_,d,rfl⟩ := ob
  cases d with
  | skip next => exact .inl ⟨_,_,next,rfl⟩
  | take next => exact .inr ⟨_,_,next,rfl⟩

theorem spell_input (ps : List CodePoint) : spelling (input ps) = ps.map Fin.val := by
  induction ps with
  | nil => rfl
  | cons x xs ih => simp [input,spelling] at *; exact ih

theorem Observed.chars (ob : Observed (.chars codes :: rest) nodes) :
    ∃ ts tail, nodes = .terminal ts :: tail ∧ spelling ts = codes ∧ Observed rest tail := by
  obtain ⟨_,_,d,rfl⟩ := ob
  cases d with
  | chars h next =>
    exact ⟨_,_,rfl,by simpa [spell_input] using h,⟨_,_,next,rfl⟩⟩

theorem Observed.space (ob : Observed [.char .space] nodes) :
    ∃ p : CodePoint, nodes = [.terminal (input [p])] ∧ Class.space.accepts p := by
  obtain ⟨_,_,d,rfl⟩ := ob
  cases d with
  | char h next =>
    cases next
    exact ⟨_,rfl,h⟩

theorem singleton_forest (p : Parse {} nt [] ts) : p.forest = [root p] := by
  cases p with
  | call _ _ _ _ tail => cases tail; simp [root,Derivation.forest]

theorem root_observed (p : RuntimeParse nt s) :
    Child nt (root p) ∧ (root p).text = (UTF16.stringToCodePoints s).map Fin.val := by
  have first : Observed [.call nt []] p.forest := ⟨_,_,p,rfl⟩
  obtain ⟨child,eq,seen⟩ := first.only no_args
  have h := singleton_forest p
  rw [h] at eq
  have span := p.forest_span
  rw [h] at span
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at span
  refine ⟨by rwa [List.cons.inj eq |>.1],?_⟩
  unfold Node.text
  rw [span]
  simp [spell_input]

theorem tree_text (nt : NT) (nodes : List Node) :
    (treeOf nt nodes).text = nodes.flatMap Node.text := by
  simp [treeOf,Node.text,Node.span,spelling,List.flatMap_assoc]
  rfl

def point (n : Nat) : CodePoint := ⟨n % 1114112,Nat.mod_lt _ (by decide)⟩
def tokens (xs : List Nat) := input (xs.map point)

theorem tokens_append (xs ys : List Nat) : tokens (xs ++ ys) = tokens xs ++ tokens ys := by
  simp [tokens,input]

/-- A continuation-independent derivation, appendable in front of any
remaining input. Uses actual generated grammar rules throughout. -/
def Accepts (atoms : List Atom) (xs : List Nat) : Prop :=
  ∀ rest, Nonempty (Derivation {} (productions {}) off atoms (tokens xs ++ rest) rest)

def Reads (nt : NT) (xs : List Nat) :=
  ∃ rhs, Rule.mk [] rhs .always ∈ productions {} nt ∧ Accepts rhs xs

theorem Accepts.done : Accepts [] [] := fun _ => ⟨.done⟩

theorem Accepts.skip (next : Accepts rest xs) : Accepts (.opt atom :: rest) xs := by
  intro ts
  obtain ⟨tail⟩ := next ts
  exact ⟨.skip tail⟩

theorem Accepts.take (next : Accepts (atom :: rest) xs) : Accepts (.opt atom :: rest) xs := by
  intro ts
  obtain ⟨tail⟩ := next ts
  exact ⟨.take tail⟩

theorem Accepts.chars (codes : List Nat) (ok : ∀ c ∈ codes, c < 1114112)
    (next : Accepts rest xs) : Accepts (.chars codes :: rest) (codes ++ xs) := by
  intro ts
  obtain ⟨tail⟩ := next ts
  rw [tokens_append,List.append_assoc]
  refine ⟨.chars (ps := codes.map point) ?_ tail⟩
  rw [List.map_map]
  exact List.map_congr_left (fun c hc => Nat.mod_eq_of_lt (ok c hc)) |>.trans (List.map_id _)

theorem Accepts.charSpace (c : Nat) (ok : Class.space.accepts (point c)) :
    Accepts [.char .space] [c] := fun _ => ⟨.char ok .done⟩

theorem Reads.always {rhs : List Atom} {nt : NT} {xs : List Nat}
    (member : Rule.mk [] rhs .always ∈ productions {} nt) (sub : Accepts rhs xs) :
    Reads nt xs := ⟨rhs,member,sub⟩

theorem Reads.cons (first : Reads nt xs) (disabled : Disabled args) (next : Accepts rest ys) :
    Accepts (.call nt args :: rest) (xs ++ ys) := by
  obtain ⟨rhs,h,hb⟩ := first
  intro ts
  obtain ⟨tail⟩ := next ts
  obtain ⟨child⟩ := hb (tokens ys ++ ts)
  rw [tokens_append,List.append_assoc]
  refine ⟨.call (part := tokens xs) h (by simp) ?_ rfl tail⟩
  rw [show bindArgs {} off args = off from disabled]
  exact child

theorem Reads.asArg (first : Reads nt xs) (disabled : Disabled args) :
    Accepts [.call nt args] xs := by
  simpa using first.cons disabled Accepts.done

end Ecma262.Grammar.StringNumeric
