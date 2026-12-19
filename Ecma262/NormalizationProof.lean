module

public import Ecma262.NormalizationProof.Boundary
public import Ecma262.NormalizationProof.Surrogates

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization UTF16

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def SeparateHead (prior : Prop) : Units → Prop
  | [] => True
  | u :: _ => ¬(prior ∧ trail u)

theorem scan_separated (us : Units) (prior : Prop) (ok : SeparateHead prior us) :
    Separated prior ((scan us).map Read.point) := by
  induction us using scan.induct generalizing prior with
  | case1 => trivial
  | case2 u =>
    simp only [scan,List.map_cons,List.map_nil,Separated,readOne]
    exact ⟨ok,trivial⟩
  | case3 u v rest pairOk ih =>
    simp only [scan,dite_eq_left pairOk,List.map_cons,Separated]
    have high : ¬High (pair u v pairOk) := by unfold High pair; dsimp; omega
    have low : ¬Low (pair u v pairOk) := by unfold Low pair; dsimp; omega
    exact ⟨fun bad => low bad.2,ih _ (by cases rest <;> simp [SeparateHead,high])⟩
  | case4 u v rest splitPair ih =>
    simp only [scan,dite_eq_right splitPair,List.map_cons,Separated,readOne]
    exact ⟨ok,ih _ splitPair⟩

theorem separated_encode (ok : Separated prior ps) :
    SeparateHead prior (ps.flatMap encode) := by
  cases ps with
  | nil => trivial
  | cons p ps =>
    rw [List.flatMap_cons,encode]
    split
    · exact ok.1
    · simp only [List.cons_append,SeparateHead]
      intro bad
      have low := bad.2
      unfold trail at low
      dsimp at low
      omega

private theorem scan_pair (u v : Unit16) (valid : lead u ∧ trail v) (us : Units)
    (eq : pair u v valid = p) (more : (scan us).map Read.point = ps) :
    (scan (u :: v :: us)).map Read.point = p :: ps := by
  rw [scan,dite_eq_left valid,List.map_cons,more]
  exact congrArg (· :: ps) eq

theorem scan_encode (ok : Separated prior ps) :
    (scan (ps.flatMap encode)).map Read.point = ps := by
  induction ps generalizing prior with
  | nil => rfl
  | cons p ps ih =>
    have rest := ih ok.2
    have first := separated_encode ok.2
    rw [List.flatMap_cons,encode]
    split
    · generalize eq : ps.flatMap encode = us at rest first ⊢
      cases us with
      | nil => rw [← rest]; rfl
      | cons u us =>
        rename_i bound
        let head : Unit16 := ⟨p.val,bound⟩
        have nonpair : ¬(lead head ∧ trail u) := first
        change (scan (head :: u :: us)).map Read.point = _
        rw [scan,dite_eq_right nonpair,List.map_cons,rest]
        rfl
    · rename_i large
      let hi : Unit16 := ⟨55296 + (p.val - 65536) / 1024,by omega⟩
      let lo : Unit16 := ⟨56320 + (p.val - 65536) % 1024,by omega⟩
      have valid : lead hi ∧ trail lo := by unfold lead trail hi lo; dsimp; omega
      change (scan (hi :: lo :: ps.flatMap encode)).map Read.point = _
      have eq : pair hi lo valid = p := by
        have numeric : 65536 + (hi.val - 55296) * 1024 + (lo.val - 56320) = p.val := by
          dsimp [hi,lo]; omega
        exact Fin.ext numeric
      exact scan_pair hi lo valid _ eq rest

theorem codepoints_separated (s : JSString) : Separated False (stringToCodePoints s) :=
  scan_separated s.val False (by cases s.val <;> simp [SeparateHead])

theorem reencode (form : Form) (s out : JSString) (encoded : out.val = normalizeUnits form s) :
    stringToCodePoints out = normalizePoints form (stringToCodePoints s) := by
  rw [stringToCodePoints,encoded]
  exact scan_encode ((normalized_separated form _ _).mpr (codepoints_separated s))

theorem string_lone (form : Form) (s out : JSString) (encoded : out.val = normalizeUnits form s) :
    lone (stringToCodePoints out) = lone (stringToCodePoints s) := by
  rw [reencode form s out encoded,normalization_lone]

/-- UTF-16 idempotence. Re-encoding the result of any of the four forms
cannot introduce a new surrogate pair, even on ill-formed input. -/
theorem units_idempotent (form : Form) (s out : JSString)
    (encoded : out.val = normalizeUnits form s) : normalizeUnits form out = out.val := by
  rw [normalizeUnits,reencode form s out encoded,normalize_idempotent]
  exact encoded.symm

/-- Unicode 18 §3.11.7 D118–D121 and UAX #15. First follow only the
eligible direct mappings, then exchange reorderable neighbors until
none remain. The composed forms finally perform the full backward
search and blocking test over each prefix. -/
def Normalizes (form : Form) (xs ys : List CodePoint) : Prop :=
  ∃ expanded ordered,
    FullList form.compatible xs expanded ∧ Exchanges expanded ordered ∧ InOrder ordered ∧
      ys = if form.composed then reference ordered else ordered

theorem exact_points (form : Form) (xs ys : List CodePoint) :
    normalizePoints form xs = ys ↔ Normalizes form xs ys := by
  constructor
  · rintro rfl
    obtain ⟨expanded,parts,path,sorted⟩ := (decompose_exact form.compatible xs _).mp rfl
    refine ⟨expanded,_,parts,path,sorted,?_⟩
    simp only [normalizePoints,compose_exact sorted]
  · rintro ⟨expanded,ordered,parts,path,sorted,rfl⟩
    have eq := (decompose_exact _ _ _).mpr ⟨expanded,parts,path,sorted⟩
    simp only [normalizePoints,eq,compose_exact sorted]

theorem exact_string (form : Form) (s out : JSString) :
    out.val = normalizeUnits form s ↔
      Normalizes form (stringToCodePoints s) (stringToCodePoints out) := by
  rw [← exact_points]
  constructor
  · intro eq; exact (reencode _ _ _ eq).symm
  · intro eq
    rw [normalizeUnits,eq,stringToCodePoints,List.flatMap_map]
    exact (scan_roundtrip _).symm

theorem normalize_run (r : Realm) (δ : Dispatch) (h : Heap) (form : Form) (s out : JSString)
    (ok : Normalizes form (stringToCodePoints s) (stringToCodePoints out)) :
    Runs δ h (normalize r (.string s) (.string form.name)) h (.ok (.string out)) := by
  obtain ⟨us,bound⟩ := out
  have eq := (exact_string _ _ _).mpr ok
  change us = _ at eq
  subst us
  cases form <;> exact .step .resolve (.step (.string bound) .done)

theorem default_run (r : Realm) (δ : Dispatch) (h : Heap) (s out : JSString)
    (ok : Normalizes .nfc (stringToCodePoints s) (stringToCodePoints out)) :
    Runs δ h (normalize r (.string s) .undefined) h (.ok (.string out)) :=
  normalize_run r δ h .nfc s out ok


private def outcomeLaw {α : Type} (h h' : Heap) (op : Command α) (result : Outcome α) : Prop :=
  match op with
  | .resolve (some x) => h' = h ∧ result = .ok x
  | .string us => h' = h ∧ ∃ bound, result = .ok ⟨us,bound⟩
  | _ => True

private theorem outcome_sound {α : Type} {op : Command α} {result : Outcome α} (exec : Executes δ h op h' result) :
    outcomeLaw h h' op result := by
  cases exec <;> try exact trivial
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,_,rfl⟩

theorem normalize_exact (r : Realm) (δ : Dispatch) (h h' : Heap)
    (form : Form) (s : JSString) (result : Outcome Value) :
    Runs δ h (normalize r (.string s) (.string form.name)) h' result ↔
      h' = h ∧ ∃ out : JSString, result = .ok (.string out) ∧
        Normalizes form (stringToCodePoints s) (stringToCodePoints out) := by
  constructor
  · have selected : normalize r (.string s) (.string form.name) =
        (do
          let chosen ← required (some form)
          return .string (← buildString (normalizeUnits chosen s))) := by cases form <;> rfl
    rw [selected]
    intro run
    cases run with
    | step supplied more =>
      have info := outcome_sound supplied
      simp only [outcomeLaw] at info
      obtain ⟨rfl,rfl⟩ := info
      cases more with
      | step produced last =>
        have info := outcome_sound produced
        simp only [outcomeLaw] at info
        obtain ⟨rfl,bound,rfl⟩ := info
        cases last
        exact ⟨rfl,⟨_,bound⟩,rfl,(exact_string _ _ _).mp rfl⟩
  · rintro ⟨rfl,out,rfl,ok⟩
    exact normalize_run _ _ _ _ _ _ ok

theorem default_exact (r : Realm) (δ : Dispatch) (h h' : Heap)
    (s : JSString) (result : Outcome Value) :
    Runs δ h (normalize r (.string s) .undefined) h' result ↔
      h' = h ∧ ∃ out : JSString, result = .ok (.string out) ∧
        Normalizes .nfc (stringToCodePoints s) (stringToCodePoints out) :=
  normalize_exact r δ h h' .nfc s result

end Ecma262.Runtime.Normalization.Proof
