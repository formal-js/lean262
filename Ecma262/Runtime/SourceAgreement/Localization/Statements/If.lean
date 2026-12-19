module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Arms

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements
open Grammar Layouts Nesting

def columns (c : Config) (env : Env) (k : NT) (tail : List Tag) :=
  [Tag.word,.word,Layouts.symbol c env expr,.word,branchTag c env k] ++ tail

def IfData (c : Config) (env : Env) (ts rest : Stream) (xs : List Node) :=
  ∃ key head left right k tags widths, ts = key :: (head ++ (left ++ right)) ∧
    Closed head ∧ Arm c k left (right ++ rest) ∧ After c env rest right tags widths ∧
    xs.map tag = columns c env k tags ∧
    xs.map width = [1,1,head.length-2,1,left.length] ++ widths

def ifHeader (k : NT) := [Atom.word [105,102],.word [40],expr,.word [41],.call k (params k)]
def short := [Atom.look false [[.word [elseWord]]]]
def long (k : NT) := [Atom.word elseWord,.call k (params k)]

theorem ifRule (h : r ∈ productions c .IfStatement) :
    ∃ k ∈ names, ∃ row, r.rhs = ifHeader k ++ row ∧
      (row = short ∨ ∃ l ∈ names, row = long l) := by
  change r ∈ rulesIfStatement ++ (if c.annexB && !c.strict then rulesIfStatement_B else []) at h
  rcases List.mem_append.mp h with base|annex
  · simp only [rulesIfStatement,List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl|rfl
    · exact ⟨.Statement,by decide,_,rfl,.inr ⟨.Statement,by decide,rfl⟩⟩
    · exact ⟨.Statement,by decide,_,rfl,.inl rfl⟩
  · split at annex
    · simp only [rulesIfStatement_B,List.mem_cons,List.not_mem_nil,or_false] at annex
      rcases annex with rfl|rfl|rfl|rfl
      · exact ⟨.FunctionDeclaration,by decide,_,rfl,.inr ⟨.Statement,by decide,rfl⟩⟩
      · exact ⟨.Statement,by decide,_,rfl,.inr ⟨.FunctionDeclaration,by decide,rfl⟩⟩
      · exact ⟨.FunctionDeclaration,by decide,_,rfl,.inr ⟨.FunctionDeclaration,by decide,rfl⟩⟩
      · exact ⟨.FunctionDeclaration,by decide,_,rfl,.inl rfl⟩
    · contradiction

theorem after (d : Derivation c (productions c) env row ts rest)
    (form : row = short ∨ ∃ l ∈ names, row = long l) :
    ∃ right, ts = right ++ rest ∧ After c env rest right (d.forest.map tag) (d.forest.map width) := by
  rcases form with rfl|⟨l,m,rfl⟩
  · unfold short at d
    cases d with
    | look no tail =>
      cases tail
      exact ⟨[],rfl,.short (by simpa [List.any_cons] using no)⟩
  · unfold long at d
    cases d with
    | word e more =>
      cases more with
      | @call _ _ _ _ part _ _ _ mem en sub check tail =>
        cases tail
        exact ⟨_ :: part,rfl,.long e (k := l) ⟨m,_,_,_,mem,en,check,sub,rfl⟩⟩

theorem ifData (p : Licensed c .IfStatement env ts rest xs) : IfData c env ts rest xs := by
  obtain ⟨_,mem,_,_,d,eq⟩ := p
  obtain ⟨k,m,_,form,rule⟩ := ifRule mem
  revert eq d
  rw [form]
  simp only [ifHeader,expr,List.cons_append,List.nil_append]
  intro d eq
  generalize e : ts ++ rest = input at d eq
  subst xs
  cases d with
  | @word _ _ _ _ _ key _ more =>
    cases more with
    | @word _ _ _ _ _ op opening more =>
      cases more with
      | @call _ _ _ _ inner _ _ _ mem en sub check more =>
        cases more with
        | @word _ _ _ _ _ cl closing more =>
          cases more with
          | @call _ _ _ _ left _ _ _ child valid arm test tail =>
            obtain ⟨right,rfl,r⟩ := after tail rule
            have h := paren (ts := inner) opening closing
              (c := c) (xs := sub.forest) ⟨_,mem,en,check,sub,rfl⟩
            refine ⟨key,op :: (inner ++ [cl]),left,right,k,_,_,?_,h,
              ⟨m,_,_,_,child,valid,test,arm,rfl⟩,r,rfl,?_⟩
            · apply List.append_cancel_right (bs := rest)
              simpa [List.append_assoc] using e
            · simp only [List.length_cons,List.length_append,List.length_nil]
              rw [show inner.length + (0+1)+1-2 = inner.length by omega]
              rfl

theorem ifUnique (p : Licensed c .IfStatement env ts rest xs)
    (q : Licensed c .IfStatement env' us suffix ys)
    (eq : ts ++ rest = us ++ suffix) (a : Boundary n rest) (b : Boundary n suffix)
    (fn : PrefixUnique .FunctionDeclaration) (small : Below ts.length) :
    ts = us ∧ (env = env' → xs.map tag = ys.map tag) ∧ xs.map width = ys.map width := by
  obtain ⟨_,_,_,_,_,_,_,rfl,first,x,post,t,w⟩ := ifData p
  obtain ⟨_,_,_,_,_,_,_,rfl,second,y,other,u,v⟩ := ifData q
  simp only [List.cons_append,List.append_assoc] at eq
  obtain ⟨rfl,both⟩ := List.cons.inj eq
  obtain rfl := first.unique second both
  have branch := List.append_cancel_left both
  obtain ⟨rfl,rfl⟩ := x.unique y branch (post.boundary a) (other.boundary b) fn small
    (by simp only [List.length_cons,List.length_append];omega)
  obtain ⟨rfl,tr,wr⟩ := post.unique other (List.append_cancel_left branch) a b fn small
    (by simp only [List.length_cons,List.length_append];omega)
  exact ⟨rfl,by rintro rfl;rw [t,u,tr rfl],by rw [w,v,wr]⟩

theorem ifStatement (fn : PrefixUnique .FunctionDeclaration)
    (stmt : PrefixUnique .Statement) : Stable .IfStatement := by
  intro _ _ _ _ _ _ p q
  obtain ⟨_,same,widths⟩ := ifUnique p q rfl (.inl rfl) (.inl rfl) fn (fun a b e x y _ => stmt a b e x y)
  exact ⟨same rfl,widths⟩

end Ecma262.Runtime.SourceAgreement.Localization.Statements
