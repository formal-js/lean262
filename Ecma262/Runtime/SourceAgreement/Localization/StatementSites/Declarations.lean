module

public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites.Check
public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Semis

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites
open Grammar Layouts Nesting Categories Chains
namespace Headers

def Shaped (s : Cursor) (ts : Stream) :=
  ∃ pre t tail, ts = pre ++ t :: tail ∧ walk s pre = some (ready 0) ∧
    advance (ready 0) t = none ∧ Enclosure.Whole (t :: tail) ∧ depth (t :: tail) = 0

private theorem notFurther (a : walk s pre = some (ready 0))
    (stop : advance (ready 0) t = none)
    (b : walk s (pre ++ extra) = some (ready 0)) (eq : t :: tail = extra ++ rest) :
    extra = [] := by
  cases extra with
  | nil => rfl
  | cons u more =>
    cases eq
    rw [append,a] at b
    simp [walk,stop] at b

theorem Shaped.unique (p : Shaped s ts) (q : Shaped s us)
    (eq : ts ++ rest = us ++ suffix) : ts = us := by
  obtain ⟨pre,t,tail,rfl,a,b,x,d⟩ := p
  obtain ⟨front,u,more,rfl,f,g,y,e⟩ := q
  simp only [List.append_assoc,List.cons_append] at eq
  have same : pre = front := by
    rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,k⟩|⟨extra,rfl,k⟩
    · rw [notFurther a b f k,List.append_nil]
    · rw [notFurther f g a k,List.append_nil]
  subst front
  exact congrArg (pre ++ ·) (x.unique y d e (List.append_cancel_left eq))

theorem Reads.before (p : Reads s (ready 0) ts) (q : Shaped (ready 0) us) :
    Shaped s (ts ++ us) := by
  obtain ⟨front,t,tail,rfl,a,b,x,d⟩ := q
  refine ⟨ts ++ front,t,tail,by rw [List.append_assoc],?_,b,x,d⟩
  have yes := p 0 (Int.le_refl _)
  simp [raise] at yes
  rw [append,yes]; exact a

theorem separate (f : Fits c env (as ++ bs) xs) :
    ∃ ys zs, xs = ys ++ zs ∧ Fits c env as ys ∧ Fits c env bs zs := by
  induction as generalizing xs with
  | nil => exact ⟨[],_,rfl,.done,f⟩
  | cons a as ih =>
    rw [List.cons_append] at f
    cases f with
    | word t more =>
      obtain ⟨_,_,rfl,p,q⟩ := ih more
      exact ⟨_,_,rfl,.word t p,q⟩
    | token more =>
      obtain ⟨_,_,rfl,p,q⟩ := ih more
      exact ⟨_,_,rfl,.token p,q⟩
    | call syn lic more =>
      obtain ⟨_,_,rfl,p,q⟩ := ih more
      exact ⟨_,_,rfl,.call syn lic p,q⟩

theorem initial (p : Supplied c (ys ++ zs) rest) :
    Supplied c ys (zs.flatMap Node.span ++ rest) := by
  intro before x after eq
  subst ys
  have out := p before x (after ++ zs) (by simp)
  simpa only [List.flatMap_append,List.append_assoc] using out

def frame (c : Config) : List Atom → Bool
  | .word [123] :: rest =>
    let slots := Atom.word [123] :: rest
    Enclosure.isolated c 0 slots && check 0 0 slots &&
      slots.all (fun a => match a with | .token .. => false | _ => true)
  | _ => false

theorem framed (f : Fits c env slots xs) (ok : frame c slots) :
    Shaped (ready 0) (xs.flatMap Node.span) := by
  unfold frame at ok
  split at ok
  · obtain ⟨both,other⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨iso,valid⟩ := Bool.and_eq_true_iff.mp both
    have whole := Enclosure.whole f iso
    have zero := (Semi.through f valid other).balance
    obtain ⟨op,ys,rfl,word,_⟩ := Holes.stripWord f
    exact ⟨[],op,_,rfl,rfl,by rw [advance,spellingOf,word];rfl,whole,zero⟩
  · contradiction

def endsInBody (c : Config) (s : Cursor) (slots : List Atom) (n : Nat) :=
  accepts s (ready 0) (slots.take n) && frame c (slots.drop n)

theorem finish (f : Fits c env slots xs) (sup : Supplied c xs rest)
    (ok : endsInBody c s slots n) : Shaped s (xs.flatMap Node.span) := by
  rw [←List.take_append_drop n slots] at f
  obtain ⟨_,_,rfl,p,q⟩ := separate f
  rw [List.flatMap_append]
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  exact (row p (initial sup) first).before (framed q last)

theorem tail (p : Licensed c .ClassTail env ts rest xs) : Shaped (ready 0) ts := by
  have cert : (rows c .ClassTail).all fun r =>
      endsInBody c (ready 0) r 0 || endsInBody c (ready 0) r 1 := by rfl
  obtain ⟨_,mem,h⟩ := layout rfl p
  rw [←p.span]
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp cert _ mem) with hit|hit <;>
    exact finish h (p.children rfl) hit

theorem classShape (p : Licensed c .ClassDeclaration env ts rest xs) : Shaped (ready (-1)) ts := by
  obtain ⟨_,mem,h⟩ := layout rfl p
  have cert : (rows c .ClassDeclaration).all fun r => match r.reverse with
    | .call .ClassTail _ :: pre => accepts (ready (-1)) (ready 0) pre.reverse
    | _ => false := by rfl
  have good := List.all_eq_true.mp cert _ mem
  split at good
  · rename_i args pre eq
    have same := congrArg List.reverse eq
    rw [List.reverse_reverse,List.reverse_cons] at same
    rw [same] at h
    have sup := p.children rfl
    rw [←p.span]
    obtain ⟨_,_,rfl,front,last⟩ := separate h
    rw [List.flatMap_append]
    cases last with
    | call _ lic more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact (row front (initial sup) good).before (tail lic)
  · contradiction

def functions := [NT.FunctionDeclaration,.GeneratorDeclaration,.AsyncFunctionDeclaration,
  .AsyncGeneratorDeclaration]

theorem functionShape (p : Licensed c nt env ts rest xs) (member : nt ∈ functions) :
    Shaped (ready (-1)) ts := by
  have check : functions.all (fun n => LexicalAudit.syntactic n &&
    (rows c n).all fun r => endsInBody c (ready (-1)) r (r.length-3)) := by rfl
  obtain ⟨syn,valid⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check _ member)
  obtain ⟨_,mem,h⟩ := layout syn p
  rw [←p.span]
  exact finish h (p.children syn) (List.all_eq_true.mp valid _ mem)

theorem hoistableShape (p : Licensed c .HoistableDeclaration env ts rest xs) :
    Shaped (ready (-1)) ts := by
  obtain ⟨_,mem,h⟩ := layout rfl p
  change _ ∈ functions.map (fun nt => [Atom.call nt [.pass .Yield,.pass .Await,.pass .Default]]) at mem
  obtain ⟨n,k,rfl⟩ := List.mem_map.mp mem
  cases h with
  | call _ lic more =>
    cases more
    rw [←p.span,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
    exact functionShape lic k

end Headers

theorem classUnique : PrefixUnique .ClassDeclaration :=
  fun p q eq _ _ => (Headers.classShape p).unique (Headers.classShape q) eq

theorem hoistableUnique : PrefixUnique .HoistableDeclaration :=
  fun p q eq _ _ => (Headers.hoistableShape p).unique (Headers.hoistableShape q) eq

theorem functionUnique : PrefixUnique .FunctionDeclaration :=
  fun p q eq _ _ => (Headers.functionShape p (.head _)).unique (Headers.functionShape q (.head _)) eq

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites
