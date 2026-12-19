module

public import Ecma262.Grammar.TokenAudit.Punctuation
public import Ecma262.Grammar.Notation.Alphabet
public import Ecma262.Grammar.Notation.Exclusions
public import Ecma262.Grammar.IdentifierNames

@[expose] public section

/-! §12.7 Names and Keywords. The generated grammar's literal word
terminals (including optional ones and Annex B) use original spellings.
NullLiteral and BooleanLiteral use lexical subparses instead. -/

namespace Ecma262.Grammar.TokenAudit

open Notation IdentifierNames
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {c : Config} {nt : NT} {src : Source} {t : Token} {r : Rule} {w : List Nat}

def keywords := literals
  ["yield","await","this","new","super","target","import","meta","delete","void","typeof",
   "instanceof","in","let","const","using","var","if","else","do","while","for","of",
   "continue","break","return","with","switch","case","default","throw","try","catch",
   "finally","debugger","function","get","set","async","class","extends","static","as",
   "from","export","native","code"]

def marks := [[63,46],[47],[47,61],[125]] ++ other

def words : Atom → List (List Nat)
  | .word text => [text]
  | .opt x => words x
  | _ => []

def literalsOf (r : Rule) := r.rhs.flatMap words

theorem checked :
    (List.range (NT.ClassControlLetter.ctorIdx + 1)).all (fun i =>
      (variants (NT.ofNat i)).all fun rule =>
        (literalsOf rule).all (fun spelling => (keywords ++ marks).contains spelling)) = true := by
  decide +kernel

theorem classify (row : r ∈ productions c nt) (lit : w ∈ literalsOf r) :
    w ∈ keywords ∨ w ∈ marks := by
  have len : nt.ctorIdx < NT.ClassControlLetter.ctorIdx + 1 := by cases nt <;> decide
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  have rows := List.all_eq_true.mp checked _ (List.mem_range.mpr len)
  rw [eq] at rows
  exact List.mem_append.mp (List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp rows _ (variant row)) _ lit))

theorem escaped_not_word (esc : 92 ∈ t.text.map Fin.val)
    (row : r ∈ productions c nt) (lit : w ∈ literalsOf r) {ρ : Env} {rest : Stream} :
    ¬Derives c ρ [.word w] (t :: rest) rest := by
  have closed : (keywords ++ marks).all (fun s => !(s.contains 92)) = true := by decide
  have no := List.all_eq_true.mp closed w (List.mem_append.mpr (classify row lit))
  intro d
  rw [← (whole_token t).mp d] at no
  simp [esc] at no

theorem reserved_iff :
    lexical c .ReservedWord src [] ↔ src.map Fin.val ∈ ReservedWord := by
  have eq : productions c .ReservedWord = rows .chars ReservedWord := rfl
  rw [fixed eq]
  simp

theorem escaped_not_reserved (esc : 92 ∈ src.map Fin.val) :
    ¬lexical c .ReservedWord src [] := by
  intro d
  have closed : ReservedWord.all (fun s => !(s.contains 92)) = true := by decide
  have no := List.all_eq_true.mp closed _ (reserved_iff.mp d)
  simp [esc] at no

def admissible (word : List Nat) : Bool :=
  match word.map (Fin.ofNat 0x110000) with
  | [] => false
  | p :: ps => identifierCharAllowed true p && ps.all (identifierCharAllowed false)

theorem allowed (h : src.map Fin.val ∈ ReservedWord ∨ src.map Fin.val ∈ keywords) :
    Allowed src := by
  have table : (ReservedWord ++ keywords).all admissible = true := by decide +kernel
  have ok := List.all_eq_true.mp table _ (List.mem_append.mpr h)
  have of_val : (fun x : CodePoint => Fin.ofNat 0x110000 x.val) = id := by
    funext p
    exact Fin.ext (Nat.mod_eq_of_lt p.isLt)
  unfold admissible at ok
  rw [List.map_map,show (Fin.ofNat 0x110000 ∘ Fin.val : CodePoint → CodePoint) = id from of_val,
      List.map_id] at ok
  cases src with
  | nil => contradiction
  | cons => exact ⟨(Bool.and_eq_true_iff.mp ok).1,List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2⟩

theorem reserved_name (m : lexical c .ReservedWord src []) :
    ∃ d : Parse c .IdentifierName [] (input src), identifierCodePoints (root d) = some src :=
  (allowed (.inl (reserved_iff.mp m))).replacement c

theorem keyword_name (m : src.map Fin.val ∈ keywords) :
    ∃ d : Parse c .IdentifierName [] (input src), identifierCodePoints (root d) = some src :=
  (allowed (.inr m)).replacement c


/-- Sites witnessing every literal terminal spelling, including the
NativeFunction production from Function.prototype.toString. -/
def sites : List NT :=
  [.IdentifierReference,.PrimaryExpression,.MemberExpression,.SuperProperty,.NewTarget,
   .ImportMeta,.UnaryExpression,.RelationalExpression,.LetOrConst,.UsingDeclaration,
   .VariableStatement,.IfStatement,.DoWhileStatement,.ForStatement,.ForInOfStatement,
   .ContinueStatement,.BreakStatement,.ReturnStatement,.WithStatement,.SwitchStatement,
   .CaseClause,.DefaultClause,.ThrowStatement,.TryStatement,.Catch,.Finally,.DebuggerStatement,
   .FunctionDeclaration,.MethodDefinition,.AsyncGeneratorDeclaration,.ClassDeclaration,
   .ClassHeritage,.ClassElement,.NameSpaceImport,.FromClause,.ExportDeclaration,.NativeFunction,
   .SpreadElement,.ArrayLiteral,.ObjectLiteral,.ConditionalExpression,.OptionalChain,.UpdateExpression,
   .ExponentiationExpression,.MultiplicativeOperator,.ShiftExpression,.EqualityExpression,
   .BitwiseANDExpression,.BitwiseXORExpression,.BitwiseORExpression,.LogicalANDExpression,
   .LogicalORExpression,.CoalesceExpression,.AssignmentExpression,.AssignmentOperator,.ArrowFunction]

theorem literal_iff : (∃ (nt : NT) (r : Rule), family nt = .syntactic ∧
    r ∈ productions {} nt ∧ w ∈ literalsOf r) ↔ w ∈ keywords ∨ w ∈ marks := by
  constructor
  · rintro ⟨_,_,_,h,l⟩
    exact classify h l
  · intro m
    let mentioned := sites.flatMap (fun n => (productions {} n).flatMap literalsOf)
    have all : (keywords ++ marks).all mentioned.contains = true := by decide +kernel
    have syntactic : sites.all (fun n => family n == .syntactic) = true := by decide
    have h := List.contains_iff_mem.mp (List.all_eq_true.mp all w (List.mem_append.mpr m))
    obtain ⟨n,site,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨rule,row,seen⟩ := List.mem_flatMap.mp mem
    exact ⟨n,rule,by simpa using List.all_eq_true.mp syntactic n site,row,seen⟩

theorem identifier_iff {ρ : Env} {rest : Stream} :
    Derives c ρ [.call .Identifier []] (t :: rest) rest ↔
      lexical c .IdentifierName t.text [] ∧ t.text.map Fin.val ∉ ReservedWord := by
  rw [Notation.identifier_iff,reserved_iff]

theorem escaped_identifier {ρ : Env} {rest : Stream}
    (esc : 92 ∈ t.text.map Fin.val) :
    Derives c ρ [.call .Identifier []] (t :: rest) rest ↔ lexical c .IdentifierName t.text [] := by
  rw [Notation.identifier_iff,and_iff_left (escaped_not_reserved esc)]

end Ecma262.Grammar.TokenAudit
