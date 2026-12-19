module

public import Ecma262.Runtime.JSONAgreement.Property

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAgreement.Series
open Grammar SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {obj : Bool} {src part ts stop rest tail : Stream}
    {t l r : Token} {xs ys : List Node} {env : Env}

def container (obj : Bool) : NT := if obj then .ObjectLiteral else .ArrayLiteral
def startWord (obj : Bool) : List Nat := if obj then [123] else [91]

private def missing : List NT := excluded ++ Prefix.tracked ++
  [.ElementList,.Elision,.SpreadElement,.PropertyDefinitionList,.PropertyDefinition,
   .CoverInitializedName,.PropertyName,.LiteralPropertyName,.ComputedPropertyName,.MethodDefinition,
   .ClassElementName,.GeneratorMethod,.AsyncGeneratorMethod,.AsyncMethod]

private theorem closed (n : CodePoint) (h : n = 93 ∨ n = 125) :
    ParseFailure.Closed {} missing n := by rcases h with rfl|rfl <;> rfl

private theorem empty_list (endAt : Closing obj src)
    (license : Licensed {} (list obj) env part rest xs) (eq : part ++ rest = src) : False := by
  obtain ⟨r,mem,_,_,d,_⟩ := license
  obtain ⟨t,tail,rfl,txt⟩ := endAt
  have h := closed (if obj then 125 else 93) (by cases obj <;> simp)
  have first := List.all_eq_true.mp (List.all_eq_true.mp h (list obj) (by cases obj <;> decide)) _ mem
  exact ParseFailure.Closed.noStart h d first eq
    (point (p := if obj then 125 else 93) (by cases obj <;> exact txt))

private inductive Ending : Bool → List Atom → Prop
  | direct {tag : Bool} : Ending tag [.word (close tag)]
  | comma : Ending false [.word [44],.opt (.call .Elision []),.word [93]]
  | optional : Ending true [.opt (.word [44]),.word [125]]

private inductive Body : Bool → List Atom → Prop
  | empty : Body true [.word [125]]
  | elision : Body false [.opt (.call .Elision []),.word [93]]
  | items {tag : Bool} (endAt : Ending tag ending) : Body tag (.call (list tag) forward :: ending)

private theorem rules {row : Rule} (mem : row ∈ productions {} (container obj)) :
    ∃ body, row.rhs = .word (startWord obj) :: body ∧ Body obj body := by
  cases obj
  · change row ∈ rulesArrayLiteral at mem
    simp only [rulesArrayLiteral,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨_,rfl,.elision⟩
    · exact ⟨_,rfl,.items .direct⟩
    · exact ⟨_,rfl,.items .comma⟩
  · change row ∈ rulesObjectLiteral at mem
    simp only [rulesObjectLiteral,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨_,rfl,.empty⟩
    · exact ⟨_,rfl,.items .optional⟩

private theorem Begin.notClosing (h : Begin src) (ending : Closing obj src) : False := by
  obtain ⟨_,_,rfl,_,_,square,brace⟩ := h
  obtain ⟨_,_,same,mark⟩ := ending
  cases same
  cases obj
  · exact square mark
  · exact brace mark

private theorem beforeComma (more : Expected obj stop tail) (comma : t.text.map Fin.val = [44])
    (form : Ending obj body) (d : Derivation {} (productions {}) env body (t :: tail) rest) :
    False := by
  cases form with
  | direct =>
    cases d with
    | word spell _ => rw [comma] at spell; cases obj <;> contradiction
  | comma =>
    cases d with
    | word _ d =>
      cases d with
      | take next => exact elision next more.begins
      | skip next =>
        cases next with
        | word spell done =>
          exact more.begins.notClosing (obj := false) ⟨_,_,rfl,spell⟩
  | optional =>
    cases d with
    | skip d => cases d with | word spell _ => rw [comma] at spell; contradiction
    | take d =>
      cases d with
      | word _ d =>
        cases d with
        | word spell _ => exact more.begins.notClosing (obj := true) ⟨_,_,rfl,spell⟩

private theorem finish (form : Ending obj body)
    (d : Derivation {} (productions {}) env body src rest)
    (atBoundary : Boundary obj (r :: stop) src) (ending : Closing obj (r :: stop)) :
    rest = stop ∧ d.forest = [.terminal [r]] := by
  cases atBoundary with
  | next comma more => exact (beforeComma more comma form d).elim
  | done =>
    cases form with
    | direct => cases d with | word _ next => cases next; exact ⟨rfl,rfl⟩
    | comma => cases d with | word eq _ => exact (ending.notComma eq).elim
    | optional =>
      cases d with
      | take d => cases d with | word eq _ => exact (ending.notComma eq).elim
      | skip d => cases d with | word _ next => cases next; exact ⟨rfl,rfl⟩

private theorem empty (endAt : Closing obj (r :: stop)) (ok : Body obj body)
    (d : Derivation {} (productions {}) env body (r :: stop) rest) :
    rest = stop ∧ d.forest = [.terminal [r]] := by
  cases ok with
  | empty => cases d with | word _ next => cases next; exact ⟨rfl,rfl⟩
  | elision =>
    cases d with
    | take next => exact (elision_start next rfl endAt.notComma).elim
    | skip next => cases next with | word _ last => cases last; exact ⟨rfl,rfl⟩
  | items last =>
    generalize first : r :: stop = start at d
    cases d with
    | call mem en sub ck _ => exact (empty_list endAt ⟨_,mem,en,ck,sub,rfl⟩ first.symm).elim

private theorem populated (items : Expected obj (r :: stop) (ts ++ (r :: stop)))
    (endAt : Closing obj (r :: stop)) (ok : Body obj body)
    (d : Derivation {} (productions {}) env body (ts ++ (r :: stop)) rest) :
    rest = stop ∧ ∃ kids, d.forest =
      [.production (list obj) ts (bindArgs {} env forward) kids,.terminal [r]] ∧
      Licensed {} (list obj) (bindArgs {} env forward) ts (r :: stop) kids := by
  have start := items.begins
  generalize eq : ts ++ (r :: stop) = src at d
  cases ok with
  | empty =>
    cases d with
    | word spell _ => exact (start.notClosing (obj := true) ⟨_,_,eq,spell⟩).elim
  | elision =>
    cases d with
    | take next => rw [eq] at start; exact (elision next start).elim
    | skip next =>
      cases next with
      | word spell _ => exact (start.notClosing (obj := false) ⟨_,_,eq,spell⟩).elim
  | @items ending _ last =>
    cases d with
    | call row enabled sub check next =>
      have atEnd := items.atEnd endAt ⟨_,row,enabled,check,sub,rfl⟩ eq.symm
      have same : ∀ {mid}, Boundary obj (r :: stop) mid →
          (d : Derivation {} (productions {}) env ending mid rest) → mid = r :: stop := by
        intro mid bound d
        cases bound with
        | done => rfl
        | next comma more => exact (beforeComma more comma last d).elim
      cases same atEnd next
      cases List.append_cancel_right eq
      obtain ⟨done,form⟩ := finish last next .done endAt
      exact ⟨done,_,by rw [Derivation.forest,form],_,row,enabled,check,sub,rfl⟩

private theorem unpack (ok : Licensed {} (container obj) env part rest xs)
    (eq : part ++ rest = l :: tail) :
    ∃ body, Body obj body ∧ ∃ d : Derivation {} (productions {}) env body tail rest,
      xs = .terminal [l] :: d.forest := by
  obtain ⟨rule,mem,_,_,d,rfl⟩ := ok
  obtain ⟨body,rhs,kind⟩ := rules mem
  generalize e : rule.rhs = row at d
  rw [rhs] at e
  cases e
  generalize actual : part ++ rest = src at d
  rw [eq] at actual
  cases actual
  cases d with
  | word _ sub => exact ⟨_,kind,sub,rfl⟩

theorem empty_result (endAt : Closing obj (r :: stop)) :
    Stops (container obj) ([l,r] ++ stop) stop ∧
    Determined (container obj) clear [l,r] stop := by
  have shape {env part rest xs} (ok : Licensed {} (container obj) env part rest xs)
      (eq : part ++ rest = l :: r :: stop) :
      rest = stop ∧ xs = [.terminal [l],.terminal [r]] := by
    obtain ⟨_,form,d,rfl⟩ := unpack ok eq
    obtain ⟨same,last⟩ := empty endAt form d
    rw [last]
    exact ⟨same,rfl⟩
  refine ⟨fun _ _ _ _ h eq => (shape h eq).1,?_⟩
  intro xs ys x y a b first second
  cases (shape a rfl).2
  cases (shape b rfl).2
  obtain ⟨_,rfl,u⟩ := kids_refine first (by cases obj <;> rfl)
  obtain ⟨_,rfl,v⟩ := kids_refine second (by cases obj <;> rfl)
  obtain ⟨_,rfl,p⟩ := u.mark
  obtain ⟨_,rfl,q⟩ := v.mark
  obtain ⟨_,rfl,left⟩ := p.mark
  obtain ⟨_,rfl,right⟩ := q.mark
  rw [List.length_eq_zero_iff.mp left.1.symm,List.length_eq_zero_iff.mp right.1.symm]

theorem full_result (items : Expected obj (r :: stop) (ts ++ (r :: stop)))
    (endAt : Closing obj (r :: stop)) :
    Stops (container obj) ((l :: (ts ++ [r])) ++ stop) stop ∧
    Determined (container obj) clear (l :: (ts ++ [r])) stop := by
  have shape {env part rest xs} (ok : Licensed {} (container obj) env part rest xs)
      (eq : part ++ rest = (l :: (ts ++ [r])) ++ stop) :
      rest = stop ∧ ∃ kids, xs = surround (some l) (.production (list obj) ts
        (bindArgs {} env forward) kids) r ∧ Licensed {} (list obj) (bindArgs {} env forward)
          ts (r :: stop) kids := by
    rw [List.cons_append,List.append_assoc,List.singleton_append] at eq
    obtain ⟨_,form,d,rfl⟩ := unpack ok eq
    obtain ⟨same,_,last,h⟩ := populated items endAt form d
    exact ⟨same,_,by rw [last];rfl,h⟩
  refine ⟨fun _ _ _ _ h eq => (shape h eq).1,?_⟩
  intro xs ys x y a b first second
  obtain ⟨_,_,rfl,p⟩ := shape a rfl
  obtain ⟨_,_,rfl,q⟩ := shape b rfl
  obtain ⟨_,rfl,u⟩ := surround_refined first (by cases obj <;> rfl)
  obtain ⟨_,rfl,v⟩ := surround_refined second (by cases obj <;> rfl)
  have eq : bindArgs {} clear forward = clear := by funext p; cases p <;> rfl
  rw [eq] at p q u v
  rw [items.unique endAt p q u v]

theorem value (left : l.text.map Fin.val = startWord obj)
    (clean : JSONScript.Lexical.Starter l.text) (follow : Follows stop)
    (result : Stops (container obj) ((l :: ts) ++ stop) stop ∧
      Determined (container obj) clear (l :: ts) stop) :
    ValueAt (l :: ts) stop := by
  have pass : bindArgs {} clear forward = clear := by funext p; cases p <;> rfl
  cases obj
  · have h : Prefix.At .array ((l :: ts) ++ stop) stop :=
      Prefix.make follow clean (by rw [left];rfl) (by simp) (fun _ => result.1) (by simp) (by simp)
    apply h.value
    apply h.unary (by decide)
    refine h.transfer rfl (fun _ => rfl) ?_
    rw [show bindArgs {} clear [.pass .Yield,.pass .Await] = clear from pass]
    exact result.2
  · have h : Prefix.At .object ((l :: ts) ++ stop) stop :=
      Prefix.make follow clean (by rw [left];rfl) (by simp) (by simp) (fun _ => result.1) (by simp)
    apply h.value
    apply h.unary (by decide)
    refine h.transfer rfl (fun _ => rfl) ?_
    rw [show bindArgs {} clear [.pass .Yield,.pass .Await] = clear from pass]
    exact result.2

end Ecma262.Runtime.JSONAgreement.Series
