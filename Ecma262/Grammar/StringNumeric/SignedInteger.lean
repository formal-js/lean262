module

public import Ecma262.Grammar.StringNumeric.Padding

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

theorem read_iff (base : Radix) (xs : List Nat) :
    (∃ n, readDigits base xs = some n) ↔
      xs ≠ [] ∧ ∀ c ∈ xs, digitValue c < base.val := by
  let step : Nat → Nat → Option Nat := fun acc c => do
    guard (digitValue c < base.val)
    pure (acc * base.val + digitValue c : Nat)
  have aux (xs : List Nat) (acc : Nat) :
      (∃ n, xs.foldlM step acc = some n) ↔ ∀ c ∈ xs, digitValue c < base.val := by
    induction xs generalizing acc with
    | nil => exact ⟨fun _ => by simp,fun _ => ⟨acc,rfl⟩⟩
    | cons c cs ih =>
      by_cases h : digitValue c < base.val
      · have value : step acc c = some (acc * base.val + digitValue c) := by
          simp [step,guard,h]
        rw [List.foldlM_cons,value]
        simpa [h] using ih (acc * base.val + digitValue c)
      · have value : step acc c = none := by simp [step,guard,h]
        rw [List.foldlM_cons,value]
        simp [h]
  cases xs with
  | nil => rw [show readDigits base [] = none by rfl]; simp
  | cons d ds =>
    rw [and_iff_right (List.cons_ne_nil _ _)]
    exact aux (d::ds) 0

theorem scan_digits (b : Base) (ok : readDigits b.radix xs = some n) :
    Plain xs ∧ Reads b.digits xs := by
  obtain ⟨ne,h⟩ := (read_iff b.radix xs).mp ⟨n,ok⟩
  exact ⟨b.plain h,digits_reads b ne h⟩

def DecimalChars (xs : List Nat) :=
  ∀ c ∈ xs, (43 ≤ c ∧ c ≤ 57) ∨ c = 69 ∨ c = 101

theorem DecimalChars.plain (h : DecimalChars xs) : Plain xs := by
  intro c hc
  have := h c hc
  omega

theorem DecimalChars.append (a : DecimalChars xs) (b : DecimalChars ys) :
    DecimalChars (xs ++ ys) := by
  exact fun c h => (List.mem_append.mp h).elim (a c) (b c)

theorem DecimalChars.no_base (h : DecimalChars xs) : nonDecimal xs = none := by
  match xs with
  | [] | [_] => simp [nonDecimal]
  | a::b::xs =>
    have := h b (by simp)
    unfold nonDecimal
    split
    · simp_all only [List.cons.injEq]; repeat first | rfl | omega | split
    · rfl

theorem decimal_digits (ok : Child .DecimalDigits d) :
    d.text ≠ [] ∧ DecimalMV.Valid d.text ∧ DecimalChars d.text ∧ d.digits = d.text := by
  obtain ⟨ne,h⟩ := digits_sound .dec d ok
  have valid : DecimalMV.Valid d.text := fun c hc => (decimal_test c).mp (h c hc)
  have alphabet : DecimalChars d.text := by
    intro c hc
    have := valid c hc
    omega
  exact ⟨ne,valid,alphabet,alphabet.plain.digits⟩

def signedRules (nt : NT) (args : List Argument) : List Rule :=
  [⟨[],[.call nt args],.always⟩,⟨[],[.chars [43],.call nt args],.always⟩,
    ⟨[],[.chars [45],.call nt args],.always⟩]

theorem signed_child (ok : Child nt node) (disabled : Disabled args)
    (rules : productions {} nt = signedRules inner args) :
    ∃ child, Child inner child ∧
      (node = treeOf nt [child] ∨ ∃ ts, node = treeOf nt [.terminal ts,child] ∧
        (spelling ts = [43] ∨ spelling ts = [45])) := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  rw [rules] at m
  simp only [signedRules,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · obtain ⟨c,rfl,ob⟩ := h.only disabled
    exact ⟨_,ob,.inl rfl⟩
  · obtain ⟨ts,tail,rfl,spell,h⟩ := h.chars
    obtain ⟨c,rfl,ob⟩ := h.only disabled
    exact ⟨_,ob,.inr ⟨ts,rfl,.inl spell⟩⟩
  · obtain ⟨ts,tail,rfl,spell,h⟩ := h.chars
    obtain ⟨c,rfl,ob⟩ := h.only disabled
    exact ⟨_,ob,.inr ⟨ts,rfl,.inr spell⟩⟩

theorem signed_reads (spell : sign xs = (neg,body)) (reads : Reads inner body)
    (plain : Plain body) (disabled : Disabled args)
    (rules : productions {} nt = signedRules inner args) : Plain xs ∧ Reads nt xs := by
  have sub := reads.asArg disabled
  unfold sign at spell
  split at spell
  · obtain ⟨_,rfl⟩ := Prod.mk.inj spell
    exact ⟨Plain.append (xs:=[43]) (by simp [Plain]) plain,
      Reads.always (by rw [rules]; exact .tail _ (.head _)) (Accepts.chars [43] (by simp) sub)⟩
  · obtain ⟨_,rfl⟩ := Prod.mk.inj spell
    exact ⟨Plain.append (xs:=[45]) (by simp [Plain]) plain,
      Reads.always (by rw [rules]; exact .tail _ (.tail _ (.head _))) (Accepts.chars [45] (by simp) sub)⟩
  · obtain ⟨_,rfl⟩ := Prod.mk.inj spell
    exact ⟨plain,Reads.always (by rw [rules]; exact .head _) sub⟩

theorem signed_scan (ok : signedInteger xs = some n) : Plain xs ∧ Reads .SignedInteger xs := by
  generalize spelling : sign xs = pair
  obtain ⟨neg,body⟩ := pair
  unfold signedInteger at ok
  rw [spelling] at ok
  cases h : readDigits decimal body with
  | none => simp [h] at ok
  | some m =>
    obtain ⟨plain,reads⟩ := scan_digits .dec h
    exact signed_reads spelling reads plain pass_sep rfl

@[simp] theorem terminal_text (ts : Stream) : (Node.terminal ts).text = spelling ts := rfl

theorem sign_decimal (h : DecimalMV.Valid xs) : sign xs = (false,xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have := h x (by simp)
    unfold sign
    split <;> first | rfl | (simp_all only [List.cons.injEq]; omega)

theorem signed_sound (ok : Child .SignedInteger node) :
    DecimalChars node.text ∧ node.text ≠ [] ∧
      ∃ n, signedIntegerMV node = some n ∧ signedInteger node.text = some n := by
  obtain ⟨d,hd,shape⟩ := signed_child (inner:=.DecimalDigits) ok pass_sep rfl
  obtain ⟨ne,valid,chars,eq⟩ := decimal_digits hd
  have read := read_decimal _ valid ne
  rcases shape with rfl | ⟨ts,rfl,h | h⟩
  · rw [tree_text]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine ⟨chars,ne,_,?_,signed_integer _ _ _ (sign_decimal valid) valid ne⟩
    simp [treeOf,signedIntegerMV,eq,read,Number.signed]
  · rw [tree_text]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,terminal_text,h]
    refine ⟨DecimalChars.append (by simp [DecimalChars]) chars,by simp,_,?_,
      signed_integer _ d.text false rfl valid ne⟩
    simp [treeOf,signedIntegerMV,eq,read,h]
  · rw [tree_text]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,terminal_text,h]
    refine ⟨DecimalChars.append (by simp [DecimalChars]) chars,by simp,_,?_,
      signed_integer _ d.text true rfl valid ne⟩
    simp [treeOf,signedIntegerMV,eq,read,h]

end Ecma262.Grammar.StringNumeric
