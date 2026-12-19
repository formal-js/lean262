module

public import Ecma262.RegExp.Reader.Escape.Mixed
public import Ecma262.RegExp.Reader.Escape.Quantified

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed.Compact
open Grammar PatternGrammar Context Slashes.DecimalTree
open Slashes (numeral numeral_ok braces)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev k : Context := ⟨false,false,false,rfl⟩
abbrev contextFlags : Flags false JSString.empty := ⟨rfl,by decide,rfl⟩

abbrev ch (v : CodePoint) : Source := 92 :: 117 :: quad v

def uniChildren (v : CodePoint) :=
  [prod k k.charEnv .RegExpUnicodeEscapeSequence single (117 :: quad v) (quadChildren k v)]

def atom (v : CodePoint) :=
  Node.production .Atom (input (ch v)) k.env (escChildren k (117 :: quad v) (uniChildren v))

abbrev lineTerm := Node.production .Term (input (ch 56)) k.env [atom 56]

def suffixText (ds : Source) := ch 57 ++ braces ds
def compactText (ds : Source) := ch 56 ++ suffixText ds

def suffixNode (ds : Source) (ns : List Node) :=
  Node.production .Term (input (suffixText ds)) k.env [atom 57,quant ds ns]

def first :=
  Node.production .Alternative (input (ch 56)) k.env
    [.production .Alternative [] k.env [],lineTerm]

def both (ds : Source) (ns : List Node) :=
  Node.production .Alternative (input (compactText ds)) k.env [first,suffixNode ds ns]

def candidate (ds : Source) (ns : List Node) :=
  let ts := input (compactText ds)
  Node.production .Pattern ts k.env [.production .Disjunction ts k.env [both ds ns]]

abbrev SingleRead (nt : NT) (xs : Source) (node : Node) :=
  Builds k k.env [.call nt Context.pass] xs [node]

theorem read_atom {v : CodePoint} (h : v = 56 ∨ v = 57) :
    SingleRead .Atom (ch v) (atom v) := by
  unfold atom
  apply through
  refine wrap [.chars [92],.call .AtomEscape atomArgs] (.tail _ (.tail _ (.head _))) (by decide) ?_
  rw [k.same]
  refine Builds.plus (termChars [92]) ?_
  refine wrap [.call .CharacterEscape single] (by rw [k.atom_escape_rules]; exact .tail _ (.tail _ (.head _)))
    (by decide) ?_
  exact wrap [.call .RegExpUnicodeEscapeSequence single] (by rw [k.char_escape_rules];decide)
    (by decide) (readEscape k h)

theorem read_first : SingleRead .Alternative (ch 56) first := by
  have start : SingleRead .Alternative [] (.production .Alternative [] k.env []) :=
    through k _ _ (wrap [] (.head _) (by decide) empty)
  have term : SingleRead .Term (ch 56) lineTerm :=
    Mixed.term k .Atom _ (.tail _ (.head _)) (read_atom (.inl rfl))
  unfold first
  apply through
  refine wrap [.call .Alternative Context.pass,.call .Term Context.pass] (.tail _ (.head _)) (by decide) ?_
  rw [k.same]
  exact Builds.plus start term

theorem read_suffix {ds ns} (q : Reads inner .Quantifier [] (braces ds) (qChildren ds ns)) :
    SingleRead .Term (suffixText ds) (suffixNode ds ns) := by
  have qread : Builds k k.env [.call .Quantifier []] (braces ds) [quant ds ns] := by
    have eq : inner = k.env := by funext p;cases p <;> rfl
    rw [eq] at q
    intro body tail finish next yes
    exact q next yes
  unfold suffixNode
  apply through
  refine wrap [.call .Atom Context.pass,.call .Quantifier []]
    (by rw [k.term_rules];exact .tail _ (.tail _ (.head _))) (by decide) ?_
  rw [k.same]
  exact Builds.plus (read_atom (.inr rfl)) qread

theorem read_candidate (ds : Source) (decimal : Slashes.Decimal ds) :
    ∃ ns, Slashes.DecimalTree.Clean (numeralNode ds ns) ∧
      ∃ d : Parse k.cfg .Pattern k.flags (input (compactText ds)),
        ordered d ∧ root d = candidate ds ns := by
  obtain ⟨ns,good,q⟩ := quant_read decimal
  have alt : SingleRead .Alternative (compactText ds) (both ds ns) := by
    unfold both
    apply through
    refine wrap [.call .Alternative Context.pass,.call .Term Context.pass] (.tail _ (.head _)) (by decide) ?_
    rw [k.same]
    exact Builds.plus read_first (read_suffix q)
  have disj : SingleRead .Disjunction (compactText ds)
      (.production .Disjunction (input (compactText ds)) k.env [both ds ns]) := by
    apply through
    refine wrap [.call .Alternative Context.pass] (.head _) (by decide) ?_
    rw [k.same];exact alt
  have pat : Single k (fun _ => false) .Pattern k.flags (compactText ds)
      [.production .Disjunction (input (compactText ds)) k.env [both ds ns]] :=
    wrap [.call .Disjunction Context.pass] (.head _) (by decide) disj
  obtain ⟨d,ok,tree⟩ := pat (Derivation.done (ts := [])) True.intro
  have head {ys} (r : Parse k.cfg .Pattern k.flags ys) : r.forest = [root r] := by
    cases r with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  refine ⟨ns,good,?_⟩
  rw [← List.append_nil (input (compactText ds))]
  exact ⟨d,ok,List.singleton_inj.mp ((head d).symm.trans tree)⟩

theorem clean {ds ns} (h : Slashes.DecimalTree.Clean (numeralNode ds ns)) :
    Mixed.Clean k (candidate ds ns) := by
  constructor
  · change 0 + [0 + [0 + [0,0 + [0,0 + [0 + [0,countLeftCapturingParensWithin (numeralNode ds ns),0].sum].sum].sum].sum].sum].sum = 0
    rw [h.count];rfl
  · intro path
    let atDigit := groups (numeralNode ds ns) (path ++ [0] ++ [0] ++ [1] ++ [1] ++ [0] ++ [1])
    change (((((atDigit ++ []) ++ []) ++ []) ++ []) ++ []) ++ [] = []
    unfold atDigit
    rw [h.names];rfl
  · intro pat
    let step := fun x => true && [x].all id
    let pair := fun x => true && [true,x].all id
    change step (step (pair (pair (step (true && [true,Slashes.DecimalTree.early pat (numeralNode ds ns),true].all id))))) = true
    rw [h.valid]
    rfl

def compactShape (n : Nat) : Shape := .sequence (.sequence .empty (.literal (some 8232)))
  (.quantified (.literal (some 8233)) (some 0) (some ⟨n,some n,true⟩) 0)

theorem shape_eq (n : Nat) (ns : List Node) :
    shape false (candidate (numeral n) ns) = some (compactShape n) := by
  change some (Shape.sequence (.sequence .empty (.literal (some 8232)))
    (.quantified (.literal (some 8233)) (some 0) (compileQuantifier (quant (numeral n) ns)) 0)) = _
  rw [compile_quant]
  rfl


theorem names {node : Node} (ok : Mixed.Clean k node) : captureNames node = some [] := by
  have no : locatedNodes .GroupSpecifier node = [] := ok.free []
  rw [captureNames,namedGroups,no];rfl

theorem parse (n : Nat) :
    ∃ node, success false (compactText (numeral n)) false false node ∧
      Mixed.Clean k node ∧ shape false node = some (compactShape n) := by
  obtain ⟨ns,good,d,ok,tree⟩ := read_candidate (numeral n) (numeral_ok n).1
  have h := clean good
  have valid : validPattern false (candidate (numeral n) ns) = true := by
    let t := candidate (numeral n) ns
    have no : locatedNodes .GroupSpecifier t = [] := h.free []
    have valid : validGroupNames t = true := by simp [validGroupNames,namedGroups,no]
    change (if decide (countLeftCapturingParensWithin t < 2^32 - 1) && validGroupNames t then
      t.fold (fun node below => validPatternNode false false t (countLeftCapturingParensWithin t) node &&
        below.all id) else false) = true
    have zero : countLeftCapturingParensWithin t = 0 := h.counted
    rw [valid,zero]
    exact h.valid _
  exact ⟨_,⟨0,d,ordered_recursively d ok,tree,h.counted.symm,valid⟩,h,shape_eq n ns⟩

def digitsPart (n : Nat) : Units := [123] ++ digits decimal n ++ [125]

def units (n : Nat) : Units :=
  [92,117,50,48,50,56,92,117,50,48,50,57] ++ digitsPart n

theorem units_length (n : Nat) (small : n < 2^53) :
    (units n).length ≤ 30 := by
  have upper : n < decimal.val ^ 16 := Nat.lt_of_lt_of_le small (by decide)
  have bound := Number.Rendering.digits_length_le decimal n 16 (by decide) upper
  simp only [units,digitsPart,List.length_append,List.length_cons,List.length_nil]
  omega

def output (n : Nat) (small : n < 2^53) : JSString :=
  ⟨units n,Nat.lt_of_le_of_lt (units_length n small) (by decide)⟩

theorem points_eq (n : Nat) (h : n < 2^53) :
    (output n h).val.map UTF16.single = compactText (numeral n) := by
  simp only [output,units,digitsPart,List.map_append]
  rfl

theorem scanned (n : Nat) (h : n < 2^53) :
    UTF16.stringToCodePoints (output n h) = compactText (numeral n) := by
  have scan : (UTF16.scan (digitsPart n)).map UTF16.Read.point = braces (numeral n) := by
    have eq := Slashes.compact_scan n h
    change (92 : CodePoint) :: 47 :: (UTF16.scan (digitsPart n)).map UTF16.Read.point =
      92 :: 47 :: braces (numeral n) at eq
    exact (List.cons.inj (List.cons.inj eq).2).2
  change [92,117,50,48,50,56,92,117,50,48,50,57] ++
    (UTF16.scan (digitsPart n)).map UTF16.Read.point = _
  rw [scan]
  rfl

theorem printable (n : Nat) (h : n < 2^53) : Escape.literal (output n h) JSString.empty := by
  apply Printable.lexical _ rfl
  rw [scanned]
  have ord : Printable.Body (braces (numeral n)) := by
    have tail {ds : Source} (ok : Slashes.Decimal ds) :
        Printable.Sequence (Printable.Piece false) ds := by
      have char {p : CodePoint} (d : Slashes.Digit p) : Printable.Piece false [p] := by
        unfold Slashes.Digit at d
        exact .plain p (by simp [Printable.NonTerminator]; omega) (by simp;omega) (by simp)
      induction ok with
      | one d => exact .snoc .nil (char d)
      | more _ d ih => exact .snoc ih (char d)
    exact ⟨[123],_,rfl,.plain 123 (by decide) (by decide) (by decide),
      .snoc (tail (numeral_ok n).1) (.plain 125 (by decide) (by decide) (by simp))⟩
  exact body_more (lexical_piece (p := 8232) (by unfold Simple;decide))
    (body_more (lexical_piece (p := 8233) (by unfold Simple;decide)) ord)

end Ecma262.RegExp.Reader.Respell.Mixed.Compact
