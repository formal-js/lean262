module

public import Ecma262.RegExp.Reader.Escape.EscapedRewrite

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def value (d : Nat) := if d ≤ 57 then d - 48 else if d ≤ 70 then d - 55 else d - 87

def Digit (d : Nat) : Prop :=
  NumericText.digitValue d = value d ∧ value d < 16

def Hex (ds : List Nat) := ∀ d ∈ ds, Digit d

abbrev readHex := NumericText.readDigits ⟨16,by decide⟩

variable {ds : List Nat} {c : Config} {ρ : Env} {ts rest part : Grammar.Stream}
    {body : List Atom} {nt : NT} {r : Rule} {args : List Argument}

private theorem foldDigits (valid : Hex ds) (n : Nat) :
    ds.foldlM (m := Option) (fun acc x => do
      let d := NumericText.digitValue x
      guard (d < 16)
      return acc * 16 + d) n =
    some (ds.foldl (fun acc d => 16 * acc + value d) n) ∧
    ds.foldl (fun acc d => 16 * acc + value d) n < (n+1) * 16 ^ ds.length := by
  induction ds generalizing n with
  | nil => exact ⟨rfl,by simp⟩
  | cons d ds ih =>
    obtain ⟨eq,lt⟩ := valid d (.head _)
    obtain ⟨read,bound⟩ := ih (fun x m => valid x (.tail _ m)) (16 * n + value d)
    rw [List.foldlM_cons,List.foldl_cons,List.length_cons,Nat.pow_succ,
      Nat.mul_comm (16^ds.length) 16,← Nat.mul_assoc]
    constructor
    · simp only [eq,guard,lt,ite_true,Nat.mul_comm n 16]
      exact read
    exact Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_right _ (by omega))

theorem Hex.read (valid : Hex ds) (ne : ds ≠ []) : readHex ds = some (numeralValue 16 ds) := by
  have n : ds.isEmpty = false := by simpa using ne
  simp only [readHex,NumericText.readDigits,n,Bool.not_false,guard,ite_true]
  exact (foldDigits valid 0).1

theorem Hex.bound (valid : Hex ds) (size : ds.length ≤ 4) : numeralValue 16 ds < 65536 := by
  have h : numeralValue 16 ds < (0+1) * 16 ^ ds.length := (foldDigits valid 0).2
  have lt : 16 ^ ds.length ≤ 16 ^ 4 := Nat.pow_le_pow_right (by decide) size
  omega

def hexAtom : Atom → Bool
  | .chars [x] => decide (NumericText.digitValue x = value x ∧ value x < 16)
  | .call .HexDigit [] | .call .HexDigits [.pass .Sep] | .call .HexDigits [.off .Sep] => true
  | _ => false

def singleAtom : Atom → Bool
  | .call .HexDigits _ => false
  | _ => true

private theorem route (h : hexAtom (.call nt args)) (sep : ρ .Sep = false)
    (mem : r ∈ productions c nt)
    (on : ∀ p b, (p,b) ∈ r.conditions → bindArgs c ρ args p = b) :
    bindArgs c ρ args .Sep = false ∧ r.rhs.all hexAtom = true ∧ 0 < r.rhs.length ∧
      (singleAtom (.call nt args) → r.rhs.all singleAtom = true ∧ r.rhs.length = 1) := by
  unfold hexAtom at h
  split at h <;> try contradiction
  all_goals rename_i e;cases e
  · have checked : rulesHexDigit.all (fun r =>
        r.rhs.all hexAtom && r.rhs.all singleAtom && r.rhs.length == 1) = true := rfl
    have ok := List.all_eq_true.mp checked r mem
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨rfl,ok.1.1,by omega,fun _ => ⟨ok.1.2,ok.2⟩⟩
  all_goals
    change _ ∈ rulesHexDigits at mem
    simp only [rulesHexDigits,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨by first | rfl | exact sep,rfl,by decide,by intro e;contradiction⟩
    · exact ⟨by first | rfl | exact sep,rfl,by decide,by intro e;contradiction⟩
    · have yes := on .Sep true (.head _)
      first | contradiction | exact (Bool.noConfusion (sep.symm.trans yes))



theorem sp (xs ys : Grammar.Stream) : spelling (xs ++ ys) = spelling xs ++ spelling ys := Grammar.spelling_append xs ys

private theorem single_hex {text : List Nat} (h : hexAtom (.chars text)) :
    Hex text ∧ text.length = 1 := by
  unfold hexAtom at h
  split at h <;> try contradiction
  rename_i eq
  cases eq
  exact ⟨fun x m => by cases List.mem_singleton.mp m; unfold Digit; exact of_decide_eq_true h,rfl⟩

theorem sequence (d : Chart.D c ρ body ts rest) (ok : body.all hexAtom = true)
    (sep : ρ .Sep = false) :
    let text := spelling (d.forest.flatMap Node.span)
    Hex text ∧ body.length ≤ text.length ∧
       (body.all singleAtom → text.length = body.length) := by
  induction d with
  | done => exact ⟨by simp [Hex,spelling,Derivation.forest],Nat.zero_le _,fun _ => rfl⟩
  | noLT | token | word | take | skip | char | look => contradiction
  | chars h next ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨x,one⟩ := single_hex head
    obtain ⟨y,len,fixed⟩ := ih tail sep
    simp only [Derivation.forest,List.flatMap_cons,Node.span,sp,AnnexAudit.Priority.spelled,h,
      List.length_append,List.length_cons,one,Hex,List.forall_mem_append]
    exact ⟨⟨x,y⟩,by omega,fun all => by rw [fixed (Bool.and_eq_true_iff.mp all).2,Nat.add_comm]⟩
  | call mem on sub _ next ih step =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨off,ok,n,single⟩ := route head sep mem on
    obtain ⟨x,lenX,eqX⟩ := ih ok off
    obtain ⟨y,lenY,eqY⟩ := step tail sep
    simp only [Derivation.forest,List.flatMap_cons,Node.span,sp,List.length_append,List.length_cons,
      Hex,List.forall_mem_append,← List.append_cancel_right sub.forest_span]
    refine ⟨⟨x,y⟩,by omega,?_⟩
    intro fixed
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp fixed
    obtain ⟨one,eq⟩ := single a
    rw [eqX one,eq,eqY b,Nat.add_comm]

theorem span_digits (d : Chart.D c ρ body (part ++ rest) rest)
    (ok : body.all hexAtom = true) (sep : ρ .Sep = false) :
    Hex (spelling part) ∧ body.length ≤ (spelling part).length ∧
      (body.all singleAtom → (spelling part).length = body.length) := by
  rw [← List.append_cancel_right d.forest_span]
  exact sequence d ok sep

theorem four (d : Chart.D c ρ [.call .Hex4Digits []] (part ++ rest) rest) :
    readHex (spelling part) = some (numeralValue 16 (spelling part)) ∧
      numeralValue 16 (spelling part) < 65536 := by
  generalize eq : part ++ rest = start at d
  cases d with
  | call mem _ sub _ tail =>
    cases tail
    cases List.append_cancel_right eq
    change _ ∈ rulesHex4Digits at mem
    cases List.mem_singleton.mp mem
    obtain ⟨hex,_,length⟩ := span_digits sub rfl rfl
    have size : (spelling part).length = 4 := length rfl
    exact ⟨hex.read (by intro h;rw [h] at size;contradiction),hex.bound (Nat.le_of_eq size)⟩

end Ecma262.RegExp.Reader.Leaf
