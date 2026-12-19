module

public import Ecma262.Grammar.JSONReader.Scan
public import Ecma262.Grammar.JSONReader.Number
public import Ecma262.Grammar.JSONReader.String

@[expose] public section

namespace Ecma262.Grammar.JSONReader
open Ecma262.Runtime Runtime.JSON JSONScript JSONScript.Lexical JSONScript.Projection
variable {choice : NumericText.Choice}

structure Code (choice : NumericText.Choice) (ts : Stream) (tree : Tree) where
  build : Build {} .AssignmentExpression ts
  ok : Correct choice build tree
  complete : Complete build

def keyword (nt : NT) (ps : Source)
    (rule : Rule.mk [] [.chars (ps.map Fin.val)] .always ∈ productions {} nt) :
    Parse {} nt [] (input ps) := by
  unfold Parse
  rw [← List.append_nil (input ps)]
  exact .call rule (by simp) (.chars (ps := ps) rfl .done) rfl .done

def unsigned {t : Token} {source : JSString}
    (form : JSONText.Unsigned (t.text.map Fin.val)) (spelling : t.text.flatMap UTF16.encode = source.val)
    (value : NumericText.decimalNumber choice (t.text.map Fin.val) = some n) :
    Code choice [t] (.atom source (.number n)) := by
  let parsed := Numeral.number {} t.text form
  let base : Build {} .Literal [t] := Build.token t (.tail _ (.tail _ (.head _))) parsed.val
  refine ⟨base.literal.assignment,?_,Complete.direct rfl⟩
  have ok : TokenValue choice t .NumericLiteral parsed.val source (.number n) :=
    ⟨spelling,by rw [parsed.property,value]; rfl⟩
  have text : Maps choice base.literal (.value (.atom source (.number n))) :=
    literal (token (fun _ _ => rfl) ok)
  refine ⟨assignment text,assignment_reaches ?_⟩
  intro ρ tail prior
  unfold base
  erw [numeric_route]
  exact text _ _

def negative {minus num : Token} {source : JSString} (sign : minus.text.map Fin.val = [45])
    (spell : 45 :: num.text.flatMap UTF16.encode = source.val) (tight : num.leading = [])
    (form : JSONText.Unsigned (num.text.map Fin.val))
    (result : NumericText.decimalNumber choice (45 :: num.text.map Fin.val) = some value) :
    Code choice [minus,num] (.atom source (.number value)) := by
  let p := Numeral.number {} num.text form
  let base : Build {} .Literal [num] := Build.token num (.tail _ (.tail _ (.head _))) p.val
  refine ⟨(Build.negative sign base.literal).assignment,?_,
    Complete.assignment (Complete.negative (Complete.literal (Complete.single rfl (.inl rfl))))⟩
  let raw : JSString := ⟨num.text.flatMap UTF16.encode,by
    have bound := source.property
    rw [← spell,List.length_cons] at bound
    omega⟩
  obtain ⟨x,read⟩ := (JSONText.NumberSyntax.positive form).decimal choice
  rw [negative_number choice form,read,Option.map_some] at result
  cases result
  have lit : TokenValue choice num .NumericLiteral p.val raw (.number x) :=
    ⟨rfl,by rw [p.property,read]; rfl⟩
  have text : Maps choice (Build.negative sign base.literal)
      (.value (.atom source (.number x.unaryMinus))) :=
    Projection.negative spell tight (literal (token (fun _ _ => rfl) lit))
  refine ⟨assignment text,assignment_reaches ?_⟩
  intro ρ tail prior
  simp only [Build.node,Build.negative]
  simp only [Derivation.forest,Build.call_forest]
  unfold base
  erw [leading_terminal,numeric_route]
  exact text ρ tail

def number (pending : Source) (s : JSString) (n : Number)
    (ok : JSONText.Bare choice s (.number n)) :
    Code choice (numberSpan pending s.val) (.atom s (.number n)) := by
  have parts : JSONText.NumberSyntax (s.val.map Fin.val) ∧
      NumericText.decimalNumber choice (s.val.map Fin.val) = some n := by
    cases ok; exact ⟨by assumption,by assumption⟩
  generalize eq : s.val = us at parts ⊢
  unfold numberSpan
  split
  · rename_i minus
    have tail : us = 45::us.tail := by cases us <;> simp_all
    refine negative rfl ?_ rfl ?_ ?_
    · simp only [tok,(unit_source _).1]
      exact tail.symm.trans eq.symm
    · rw [show (tok [] (us.tail.map UTF16.single)).text.map Fin.val = us.tail.map Fin.val from
        (unit_source _).2]
      have syntaxOk := parts.1
      rw [tail,List.map_cons] at syntaxOk
      generalize e : (45 : Unit16).val :: us.tail.map Fin.val = ds at syntaxOk
      cases syntaxOk with
      | negative body => exact (List.cons.inj e).2.symm ▸ body
      | positive body =>
        obtain ⟨_,_,same,range⟩ := body.head
        have bad : 45 = _ := (List.cons.inj (e.trans same)).1
        omega
    · rw [show (tok [] (us.tail.map UTF16.single)).text.map Fin.val = us.tail.map Fin.val from
        (unit_source _).2]
      have result := parts.2
      rw [tail] at result
      exact result
  · rename_i positive
    apply unsigned
    · change JSONText.Unsigned ((us.map UTF16.single).map Fin.val)
      rw [(unit_source _).2]
      have syntaxOk := parts.1
      generalize e : us.map Fin.val = ds at syntaxOk ⊢
      cases syntaxOk with
      | positive body => exact body
      | negative body =>
        cases us with
        | nil => contradiction
        | cons u us =>
          have head : u = 45 := Fin.ext (List.cons.inj e).1
          exact False.elim (positive (by rw [head]; rfl))
    · exact (unit_source _).1.trans eq.symm
    · change NumericText.decimalNumber choice ((us.map UTF16.single).map Fin.val) = _
      rw [(unit_source _).2]
      exact parts.2

set_option maxHeartbeats 1000000 in
def primitive (pending : Source) (s : JSString) (v : Value)
    (ok : Valid choice (.literal s v)) :
    Code choice (span pending (.literal s v)) (.atom s v) := by
  cases v with
  | null =>
    have eq : s = lit "null" := by cases (show JSONText.Bare choice s .null from ok); rfl
    subst s
    let p := keyword .NullLiteral [110,117,108,108] (.head _)
    exact ⟨_,direct (p := p) (t := tok pending [110,117,108,108]) (.head _) ⟨rfl,rfl⟩
      (fun _ _ => by simp [find,step,Node.symbol]),Complete.direct rfl⟩
  | boolean b =>
    cases b
    · have eq : s = lit "false" := by
        cases (show JSONText.Bare choice s (.boolean false) from ok); rfl
      subst s
      let p := keyword .BooleanLiteral [102,97,108,115,101] (.tail _ (.head _))
      exact ⟨_,direct (p := p) (t := tok pending [102,97,108,115,101]) (.tail _ (.head _)) ⟨rfl,rfl⟩
        (fun _ _ => by simp [find,step,Node.symbol]),Complete.direct rfl⟩
    · have eq : s = lit "true" := by
        cases (show JSONText.Bare choice s (.boolean true) from ok); rfl
      subst s
      let p := keyword .BooleanLiteral [116,114,117,101] (.head _)
      exact ⟨_,direct (p := p) (t := tok pending [116,114,117,101]) (.tail _ (.head _)) ⟨rfl,rfl⟩
        (fun _ _ => by simp [find,step,Node.symbol]),Complete.direct rfl⟩
  | number n => exact number pending s n ok
  | string value =>
    let t := tok pending (Quoted.points s.val)
    let p := Quotation.string {} t s value ok rfl
    exact ⟨_,direct (p := p.val) (t := t) (.tail _ (.tail _ (.tail _ (.head _))))
      ⟨Quoted.encoded_points _,p.property.2 _ _⟩
      (fun _ _ => by simp [find,step,Node.symbol]),Complete.direct rfl⟩
  | _ => exact False.elim (by simp only [Valid] at ok; cases ok)

structure Term (choice : NumericText.Choice) where
  ts : Stream
  tree : Tree
  code : Code choice ts tree

structure Items (choice : NumericText.Choice) where
  ts : Stream
  trees : List Tree
  build : Build {} .ElementList ts
  ok : Maps choice build (.elements trees)
  complete : Complete build

structure Fields (choice : NumericText.Choice) where
  ts : Stream
  pairs : List (JSString × Tree)
  build : Build {} .PropertyDefinitionList ts
  ok : Maps choice build (.properties pairs)
  complete : Complete build

structure Entry (choice : NumericText.Choice) where
  ts : Stream
  name : JSString
  tree : Tree
  build : Build {} .PropertyDefinition ts
  ok : Maps choice build (.properties [(name,tree)])
  complete : Complete build

def Items.first (v : Term choice) : Items choice :=
  ⟨v.ts,[v.tree],v.code.build.first,Projection.first v.code.ok.1,Complete.first v.code.complete⟩

def Items.next (prev : Items choice) (p : Source) (v : Term choice) : Items choice :=
  ⟨prev.ts ++ tok p [44] :: v.ts,prev.trees ++ [v.tree],
    prev.build.more (t := tok p [44]) rfl v.code.build,more prev.ok v.code.ok.1,
    Complete.more prev.complete v.code.complete⟩

def Entry.make (pending : Source) (s k : JSString) (form : JSONText.Quoted s k)
    (colon : Source) (v : Term choice) : Entry choice :=
  let t := tok pending (Quoted.points s.val)
  let p := Quotation.string {} t s k form rfl
  ⟨t :: tok colon [58] :: v.ts,k,v.tree,
    Build.property (key := t) (mark := tok colon [58]) p.val rfl v.code.build,
    property ⟨Quoted.encoded_points _,p.property.2 _ _⟩ v.code.ok.1,Complete.property v.code.complete⟩

def Fields.first (e : Entry choice) : Fields choice :=
  ⟨e.ts,[(e.name,e.tree)],Build.firstMember e.build,
    pass (fun _ => rfl) e.ok,Complete.firstMember e.complete⟩

def Fields.next (prev : Fields choice) (p : Source) (e : Entry choice) : Fields choice :=
  ⟨prev.ts ++ tok p [44] :: e.ts,prev.pairs ++ [(e.name,e.tree)],
    prev.build.nextMember (t := tok p [44]) rfl e.build,nextMember prev.ok e.ok,
    Complete.nextMember prev.complete e.complete⟩

def arrayTerm (p q : Source) (items : Option (Items choice)) : Term choice :=
  let l := tok p [91]
  let r := tok q [93]
  match items with
  | none =>
    ⟨[l,r],.array [],⟨(Build.emptyArray (l := l) (r := r) rfl rfl).asArray,
      asArray emptyArray,Complete.asArray Complete.emptyArray⟩⟩
  | some xs =>
    ⟨l :: xs.ts ++ [r],.array xs.trees,⟨(Build.array (l := l) (r := r) rfl rfl xs.build).asArray,
      asArray (array xs.ok),Complete.asArray (Complete.array xs.complete)⟩⟩

def objectTerm (p q : Source) (items : Option (Fields choice)) : Term choice :=
  let l := tok p [123]
  let r := tok q [125]
  match items with
  | none =>
    ⟨[l,r],.object [],⟨(Build.emptyObject (l := l) (r := r) rfl rfl).asObject,
      asObject emptyObject,Complete.asObject Complete.emptyObject⟩⟩
  | some xs =>
    ⟨l :: xs.ts ++ [r],.object xs.pairs,⟨(Build.object (l := l) (r := r) rfl rfl xs.build).asObject,
      asObject (object xs.ok),Complete.asObject (Complete.object xs.complete)⟩⟩

end Ecma262.Grammar.JSONReader
