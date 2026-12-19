module

public import Ecma262.Grammar.JSONReader.Terms

@[expose] public section

namespace Ecma262.Grammar.JSONReader
open Runtime.JSON

variable {choice : NumericText.Choice}

abbrev Reader (choice : NumericText.Choice) (α : Type) :=
  List (Input choice) → Option (α × List (Input choice))

def leaf : Reader choice (Term choice)
  | ⟨pending,.literal s v,h⟩ :: rest => some (⟨_,_,primitive pending s v h⟩,rest)
  | _ => none

def field (value : Reader choice (Term choice)) : Reader choice (Entry choice)
  | ⟨p,.literal s (.string k),ok⟩ :: ⟨q,.colon,_⟩ :: rest => do
    let (term,rest) ← value rest
    return (Entry.make p s k ok q term,rest)
  | _ => none

def add (first : α → β) (next : β → Source → α → β)
    (state : Option β × List (Input choice)) (reader : Reader choice α) :
    Option (Option β × List (Input choice)) :=
  match state with
  | (none,inputs) => do
    let (item,rest) ← reader inputs
    return (some (first item),rest)
  | (some before,⟨p,.comma,_⟩ :: inputs) => do
    let (item,rest) ← reader inputs
    return (some (next before p item),rest)
  | _ => none

def elements (sequence : List (Reader choice (Term choice))) : Reader choice (Option (Items choice)) :=
  fun inputs => sequence.foldlM (add Items.first Items.next) (none,inputs)

def members (sequence : List (JSString × Reader choice (Term choice))) :
    Reader choice (Option (Fields choice)) :=
  fun inputs => (sequence.map (fun x => field x.2)).foldlM (add Fields.first Fields.next) (none,inputs)

def array (sequence : List (Reader choice (Term choice))) : Reader choice (Term choice)
  | ⟨p,.leftSquare,_⟩ :: inputs => do
    let (items,⟨q,.rightSquare,_⟩ :: rest) ← elements sequence inputs | none
    return (arrayTerm p q items,rest)
  | _ => none

def object (sequence : List (JSString × Reader choice (Term choice))) : Reader choice (Term choice)
  | ⟨p,.leftBrace,_⟩ :: inputs => do
    let (items,⟨q,.rightBrace,_⟩ :: rest) ← members sequence inputs | none
    return (objectTerm p q items,rest)
  | _ => none

/-- The semantic tree directs the choice of syntactic productions.
Source tokens, including key spellings, come from the actual scan. -/
def compile (choice : NumericText.Choice) (tree : Tree) : Reader choice (Term choice) :=
  tree.fold (fun _ _ _ => leaf) (fun _ => array) (fun _ => object)

theorem compile_array (items : List Tree) :
    compile choice (.array items) = array (items.map (compile choice)) := by
  unfold compile
  rw [Tree.fold]
  congr 1
  induction items with
  | nil => rfl
  | cons t ts ih => rw [Tree.foldArray,List.map_cons,ih]

theorem compile_object (fields : List (JSString × Tree)) :
    compile choice (.object fields) = object (fields.map (fun f => (f.1,compile choice f.2))) := by
  unfold compile
  rw [Tree.fold]
  congr 1
  induction fields with
  | nil => rfl
  | cons pair ps ih =>
    obtain ⟨_,_⟩ := pair
    rw [Tree.foldObject,List.map_cons,ih]

theorem elements_append (before : List (Reader choice (Term choice))) (last : Reader choice (Term choice))
    (xs : List (Input choice)) :
    elements (before ++ [last]) xs = (elements before xs).bind
      (fun state => add Items.first Items.next state last) := by
  simp only [elements,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure]
  rfl

theorem members_append (before : List (JSString × Reader choice (Term choice))) (k : JSString)
    (last : Reader choice (Term choice)) (xs : List (Input choice)) :
    members (before ++ [(k,last)]) xs = (members before xs).bind
      (fun state => add Fields.first Fields.next state (field last)) := by
  simp only [members,List.map_append,List.map_cons,List.map_nil,List.foldlM_append,
    List.foldlM_cons,List.foldlM_nil,bind_pure]
  rfl

theorem head {xs : List (Input choice)} (eq : xs.map Input.token = t::tokens) :
    ∃ (p : Source) (ok : JSONScript.Projection.Valid choice t) (rest : List (Input choice)),
      xs = ⟨p,t,ok⟩ :: rest ∧ rest.map Input.token = tokens := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨_,_,ok⟩ := x
    obtain ⟨rfl,tail⟩ := List.cons.inj eq
    exact ⟨_,ok,_,rfl,tail⟩

theorem one {xs : List (Input choice)} (eq : xs.map Input.token = [t]) :
    ∃ (p : Source) (ok : JSONScript.Projection.Valid choice t), xs = [⟨p,t,ok⟩] := by
  obtain ⟨p,ok,rest,rfl,h⟩ := head eq
  obtain rfl := List.map_eq_nil_iff.mp h
  exact ⟨_,_,rfl⟩

theorem expand_append (xs ys : List (Input choice)) :
    expand (xs ++ ys) = expand xs ++ expand ys := List.flatMap_append

theorem expand_cons (x : Input choice) (xs : List (Input choice)) :
    expand (x::xs) = x.span ++ expand xs := rfl

/-- Every successful document supplies the exact number and kinds of
tokens needed by the compiler. The suffix is arbitrary, so the same
proof applies below any array or object, at any nesting depth. -/
theorem compiled {tokens : JSONText.Tokens} (expr : JSONText.Expression tokens tree)
    (inputs : List (Input choice)) (align : inputs.map Input.token = tokens)
    (tail : List (Input choice)) :
    ∃ code, compile choice tree (inputs ++ tail) = some (code,tail) ∧
      code.ts = expand inputs ∧ code.tree = tree := by
  induction expr using JSONText.Expression.rec
      (motive_2 := fun ts trees _ => ∀ (inputs : List (Input choice)), inputs.map Input.token = ts →
        ∀ tail, ∃ code, elements (trees.map (compile choice)) (inputs ++ tail) = some (some code,tail) ∧
          code.ts = expand inputs ∧ code.trees = trees)
      (motive_3 := fun ts fields _ => ∀ (inputs : List (Input choice)), inputs.map Input.token = ts →
        ∀ tail, ∃ code, members (fields.map (fun f => (f.1,compile choice f.2))) (inputs ++ tail) =
          some (some code,tail) ∧ code.ts = expand inputs ∧ code.pairs = fields)
      generalizing inputs tail with
  | literal =>
    obtain ⟨p,ok,rfl⟩ := one align
    refine ⟨_,rfl,?_,rfl⟩
    simp only [expand_cons,show expand (choice := choice) [] = [] from rfl,List.append_nil]
    rfl
  | emptyArray =>
    obtain ⟨p,_,_,rfl,h⟩ := head align
    obtain ⟨q,_,rfl⟩ := one h
    rw [compile_array]
    exact ⟨arrayTerm p q none,rfl,rfl,rfl⟩
  | emptyObject =>
    obtain ⟨p,_,_,rfl,h⟩ := head align
    obtain ⟨q,_,rfl⟩ := one h
    rw [compile_object]
    exact ⟨objectTerm p q none,rfl,rfl,rfl⟩
  | array _ ih =>
    obtain ⟨p,_,_,rfl,h⟩ := head align
    obtain ⟨mid,_,rfl,inside,close⟩ := List.map_eq_append_iff.mp h
    obtain ⟨q,ok,rfl⟩ := one close
    obtain ⟨code,run,tokens,trees⟩ := ih mid inside (⟨q,.rightSquare,ok⟩ :: tail)
    refine ⟨arrayTerm p q (some code),?_,?_,?_⟩
    · simp only [compile_array,List.cons_append,List.append_assoc,List.nil_append,array,run]
      rfl
    · simp only [expand_cons,expand_append,Input.span,span,arrayTerm,tokens]
      rfl
    · exact congrArg Tree.array trees
  | object _ ih =>
    obtain ⟨p,_,_,rfl,h⟩ := head align
    obtain ⟨mid,_,rfl,inside,close⟩ := List.map_eq_append_iff.mp h
    obtain ⟨q,ok,rfl⟩ := one close
    obtain ⟨code,run,tokens,pairs⟩ := ih mid inside (⟨q,.rightBrace,ok⟩ :: tail)
    refine ⟨objectTerm p q (some code),?_,?_,?_⟩
    · simp only [compile_object,List.cons_append,List.append_assoc,List.nil_append,object,run]
      rfl
    · simp only [expand_cons,expand_append,Input.span,span,objectTerm,tokens]
      rfl
    · exact congrArg Tree.object pairs
  | first _ ih =>
    rename_i inputs align tail
    obtain ⟨value,run,tokens,tree⟩ := ih inputs align tail
    refine ⟨Items.first value,?_,tokens,congrArg (fun x => [x]) tree⟩
    simp [elements,add,run]
  | more _ _ before last =>
    rename_i inputs align tail
    obtain ⟨left,_,rfl,first,next⟩ := List.map_eq_append_iff.mp align
    obtain ⟨p,ok,right,rfl,after⟩ := head next
    obtain ⟨prev,readLeft,ts,xs⟩ := before left first (⟨p,.comma,ok⟩ :: (right ++ tail))
    obtain ⟨value,readRight,us,y⟩ := last right after tail
    refine ⟨prev.next p value,?_,?_,?_⟩
    · simp only [List.map_append,List.map_cons,List.map_nil,elements_append,
        List.append_assoc,List.cons_append,readLeft,Option.bind_some]
      simp [add,readRight]
    · simp only [Items.next,expand_append,expand_cons,Input.span,span,ts,us]; rfl
    · simp only [Items.next,xs,y]
  | firstMember _ ih =>
    rename_i inputs align tail
    obtain ⟨p,key,_,rfl,next⟩ := head align
    obtain ⟨q,_,right,rfl,after⟩ := head next
    obtain ⟨value,run,tokens,tree⟩ := ih right after tail
    refine ⟨Fields.first (Entry.make p _ _ key q value),?_,?_,?_⟩
    · simp [members,add,field,run]
    · simp only [Fields.first,Entry.make,expand_cons,Input.span,span,tokens]; rfl
    · simp only [Fields.first,Entry.make,tree]
  | nextMember _ _ before last =>
    rename_i inputs align tail
    obtain ⟨left,rest,rfl,first,next⟩ := List.map_eq_append_iff.mp align
    obtain ⟨prev,readLeft,ts,xs⟩ := before left first (rest ++ tail)
    obtain ⟨p,ok,_,rfl,after⟩ := head next
    obtain ⟨q,key,_,rfl,colon⟩ := head after
    obtain ⟨z,_,right,rfl,more⟩ := head colon
    obtain ⟨value,readRight,us,y⟩ := last right more tail
    refine ⟨prev.next p (Entry.make q _ _ key z value),?_,?_,?_⟩
    · rw [List.map_append,List.map_singleton,members_append,List.append_assoc,readLeft]
      simp [add,field,readRight]
    · simp only [Fields.next,Entry.make,expand_append,expand_cons,Input.span,span,ts,us]; rfl
    · simp only [Fields.next,Entry.make,xs,y]

end Ecma262.Grammar.JSONReader
