import Ecma262.Grammar.ASI.Examples.Restrictions
import Ecma262.Grammar.ASI.Examples.Debugger
import Ecma262.Grammar.JSONScript.Contexts
import Checks.ASI

namespace Checks.ASIExamples
open Ecma262 Grammar Grammar.ASI Grammar.ASI.Operands Grammar.ASI.Examples
open Checks.ASI (same_line topRule)
open Checks.ASI.SourceCheck (Name letter longer punctuated punctuation)

def a : Token := ⟨[97],false,[]⟩
def b : Token := ⟨[98],false,[]⟩
def c : Token := ⟨[99],false,[]⟩
def d : Token := ⟨[100],false,[]⟩
def e : Token := ⟨[101],false,[]⟩
def g : Token := ⟨[103],false,[]⟩
def r : Token := ⟨[114],false,[]⟩
def assign : Token := ⟨[61],false,[]⟩
def plus : Token := ⟨[43],false,[]⟩
def slash : Token := ⟨[47],false,[]⟩
def dot : Token := ⟨[46],false,[]⟩
def lp : Token := ⟨[40],false,[]⟩
def rp : Token := ⟨[41],false,[]⟩
def nlSlash : Token := ⟨[47],true,[10]⟩
def nlInc : Token := ⟨[43,43],true,[10]⟩
def nlParen : Token := ⟨[40],true,[10]⟩

abbrev Part (nt : NT) (xs : Stream) :=
  ∀ {env args rest body out}, Derivation {} (productions {}) env body rest out →
    Derivation {} (productions {}) env (.call nt args :: body) (xs ++ rest) out

def memberName (t : Token) (lex : Name t.text)
    (notReserved : (Condition.exclude ReservedWord).holds {} (spelling [t]) = true) :
    Part .MemberExpression [t] := by
  intro env args rest body out next
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.always⟩) (.tail _ (.head _))
    (by simp) ?_ rfl .done
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [t]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) ?_ notReserved .done
  exact .token (by simpa using lex (rest := []) .done) .done

def asLHS (mem : Part .MemberExpression xs) : Part .LeftHandSideExpression xs := by
  intro env args rest body out next
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact mem .done

def asPower (lhs : Part .LeftHandSideExpression xs) : Part .ExponentiationExpression xs := by
  intro env args rest body out next
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  iterate 2 refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact lhs .done

def asProduct (pow : Part .ExponentiationExpression xs) : Part .MultiplicativeExpression xs := by
  intro env args rest body out next
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  exact pow .done

def asSum (prod : Part .MultiplicativeExpression xs) : Part .AdditiveExpression xs := by
  intro env args rest body out next
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  exact prod .done

def asAssignment (sum : Part .AdditiveExpression xs) : Part .AssignmentExpression xs := by
  intro env args rest body out next
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  iterate 10 refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact sum .done

def divided (x : Part .MultiplicativeExpression xs) (s : Token) (eq : s.text = [47])
    (y : Part .ExponentiationExpression ys) : Part .MultiplicativeExpression (xs ++ s :: ys) := by
  intro env args rest body out next
  refine Derivation.call (part := xs ++ s :: ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  rw [List.append_assoc,List.cons_append]
  refine x (rest := s :: (ys ++ rest)) ?_
  refine Derivation.call (part := [s]) (ts := ys ++ rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (by rw [eq];rfl) .done) rfl ?_
  exact y .done

def exprItem (v : Part .AssignmentExpression xs) (ok :
      ∀ rest, ([[.word [[123]]], [.word [[102,117,110,99,116,105,111,110]]],
        [.word [[97,115,121,110,99]], .noLT, .word [[102,117,110,99,116,105,111,110]]],
        [.word [[99,108,97,115,115]]], [.word [[108,101,116]], .word [[91]]]] : List (List Look)).any
        (fun w => ahead w (xs ++ semi :: rest)) = false) :
    Part .StatementListItem (xs ++ [semi]) := by
  intro env args rest body out next
  refine Derivation.call (part := xs ++ [semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := xs ++ [semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := xs ++ [semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  rw [List.append_assoc]
  refine .look (ok rest) ?_
  refine Derivation.call (part := xs) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact v .done

def single (item : Part .StatementListItem xs) : Part .StatementList xs := by
  intro env args rest body out next
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  exact item .done

def asScript (items : Part .StatementList xs) : Parse {} .Script [] xs := by
  rw [← List.append_nil xs]
  refine Derivation.call (part := xs) (ts := []) (r := ⟨[],_,.always⟩) (.head _)
    (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := xs) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact items .done

theorem incomplete (ne : xs ≠ []) (bad : punctuated xs = false) : ¬Nonempty (Parse {} .Script [] xs) := by
  rintro ⟨p⟩
  obtain ⟨r,mem,⟨d⟩⟩ := topRule p
  change r ∈ rulesScript at mem
  simp only [rulesScript,List.mem_singleton] at mem
  subst r
  cases d with
  | skip next => cases next; contradiction
  | take next => exact Bool.false_ne_true (bad.symm.trans (punctuation next rfl rfl))

def aLeft : Part .LeftHandSideExpression [a] := asLHS (memberName a (letter 97 rfl) rfl)
def bLeft : Part .LeftHandSideExpression [b] := asLHS (memberName b (letter 98 rfl) rfl)
def cLeft : Part .LeftHandSideExpression [c] := asLHS (memberName c (letter 99 rfl) rfl)
def rLeft : Part .LeftHandSideExpression [r] := asLHS (memberName r (letter 114 rfl) rfl)
def gLeft : Part .LeftHandSideExpression [g] := asLHS (memberName g (letter 103 rfl) rfl)

def quot := [a,nlSlash,r,slash,g]

def quotientScript : Parse {} .Script [] (quot ++ [semi]) :=
  asScript (single (exprItem (asAssignment (asSum
    (divided (divided (asProduct (asPower aLeft)) nlSlash rfl (asPower rLeft))
      slash rfl (asPower gLeft)))) (fun _ => rfl)))

theorem quotientSteps : Steps {} .Script [] [] quot (quot ++ [semi])
    [false,false,false,false,false,true] (roles .other quotientScript) := by
  unfold quot
  refine .copy (same_line _ _ _ _ _ rfl) (.copy ?_ ?_)
  · exact fun h => notRestricted (goal := .Script) rfl (p := a) rfl rfl (.inl rfl) h.2.1
  · iterate 3 refine .copy (same_line _ _ _ _ _ rfl) ?_
    exact .eof (incomplete (by decide) rfl) rfl

theorem slashAllowed (rest : Stream) : allowed {} .Script [] [a] nlSlash rest :=
  (allowed_suffix (goal := .Script) (t := nlSlash) (before := [a]) (c := {}) (args := [])
    rfl rfl [r,slash,g,semi] rest).mp (allowedOfParse rfl quotientScript)

theorem noSlashASI (rest : Stream) (role : SemicolonRole) :
    ¬BeforeToken {} .Script [] [a] nlSlash rest role :=
  noInsertion rfl (p := a) rfl rfl (.inl rfl) (slashAllowed rest)

theorem noRegExpReinterpretation
    (ctx : lexicalContext {} .Script [] [a] false regex tail)
    (old : Longest {} (chooseGoal false regex tail) src [47] rest) :
    ¬lookaheadAtInsertion {} .Script [] [a] false [10] src [47,114,47,103] := by
  intro probe
  have h := lookaheadAtInsertion.fixed (pending := [10]) ctx old (slashAllowed []) probe
  contradiction

def sumOf (x : Part .AdditiveExpression xs) (y : Part .MultiplicativeExpression ys) :
    Part .AdditiveExpression (xs ++ plus :: ys) := by
  intro env args rest body out next
  refine Derivation.call (part := xs ++ plus :: ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  rw [List.append_assoc,List.cons_append]
  exact x (rest := plus :: (ys ++ rest)) (.word rfl (y .done))

def setA (rhs : Part .AssignmentExpression xs) : Part .AssignmentExpression (a :: assign :: xs) := by
  intro env args rest body out next
  refine Derivation.call (part := a :: assign :: xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl next
  exact aLeft (rest := assign :: (xs ++ rest)) (.word rfl (rhs .done))

def arguments (openParen : Token) (eq : openParen.text = [40])
    (x : Part .AssignmentExpression xs) : Part .Arguments (openParen :: xs ++ [rp]) := by
  intro env args rest body out next
  refine Derivation.call (part := openParen :: xs ++ [rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  simp only [List.cons_append,List.append_assoc]
  refine .word (by rw [eq];rfl) ?_
  refine Derivation.call (part := xs) (ts := rp :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip (.word rfl .done))
  exact x .done

def noArgs : Part .Arguments [lp,rp] := by
  intro env args rest body out next
  exact Derivation.call (part := [lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl .done)) rfl next

def callMember (fn : Part .MemberExpression xs) (arguments : Part .Arguments ys) :
    Part .CallExpression (xs ++ ys) := by
  intro env args rest body out next
  refine Derivation.call (part := xs ++ ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := xs ++ ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  rw [List.append_assoc]
  exact fn (rest := ys ++ rest) (arguments .done)

def memberProperty (obj : Part .MemberExpression xs) (prop : Token) (lex : Name prop.text) :
    Part .MemberExpression (xs ++ [dot,prop]) := by
  intro env args rest body out next
  refine Derivation.call (part := xs ++ [dot,prop]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  rw [List.append_assoc]
  exact obj (rest := dot :: prop :: rest) (.word rfl (.token
    (by simpa using lex (rest := []) .done) .done))

def chained (fn : Part .CallExpression xs) (prop : Token) (lex : Name prop.text)
    (arguments : Part .Arguments ys) : Part .LeftHandSideExpression ((xs ++ [dot,prop]) ++ ys) := by
  intro env args rest body out next
  refine Derivation.call (part := (xs ++ [dot,prop]) ++ ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  refine Derivation.call (part := (xs ++ [dot,prop]) ++ ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  rw [List.append_assoc]
  refine Derivation.call (part := xs ++ [dot,prop]) (ts := ys ++ rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) ?_ rfl (arguments .done)
  rw [List.append_assoc]
  exact fn (rest := dot :: prop :: (ys ++ rest)) (.word rfl (.token
    (by simpa using lex (rest := []) .done) .done))

def hi : Token := ⟨[104,105],false,[]⟩
def exec : Token := ⟨[101,120,101,99],false,[]⟩
def map : Token := ⟨[109,97,112],false,[]⟩
def printName : Token := ⟨[112,114,105,110,116],false,[]⟩
def dLeft : Part .LeftHandSideExpression [d] := asLHS (memberName d (letter 100 rfl) rfl)
def eLeft : Part .LeftHandSideExpression [e] := asLHS (memberName e (letter 101 rfl) rfl)

def asValue (x : Part .LeftHandSideExpression xs) : Part .AssignmentExpression xs :=
  asAssignment (asSum (asProduct (asPower x)))

def mapped : Part .LeftHandSideExpression [g,dot,exec,lp,c,rp,dot,map,lp,d,rp] :=
  chained (callMember (memberProperty (memberName g (letter 103 rfl) rfl)
    exec (longer (longer (longer (letter 101 rfl) 120 rfl) 101 rfl) 99 rfl))
      (arguments lp rfl (asValue cLeft))) map (longer (longer (letter 109 rfl) 97 rfl) 112 rfl)
        (arguments lp rfl (asValue dLeft))

def divisionSource := [a,assign,b,nlSlash,hi,slash,g,dot,exec,lp,c,rp,dot,map,lp,d,rp,semi]

/-- The division example from the lexical grammar. Its expression is
a = (b / hi) / (g.exec(c).map(d)). -/
def divisionScript : Parse {} .Script [] divisionSource :=
  asScript (single (exprItem (setA (asAssignment (asSum
    (divided (divided (asProduct (asPower bLeft)) nlSlash rfl
      (asPower (asLHS (memberName hi (longer (letter 104 rfl) 105 rfl) rfl))))
        slash rfl (asPower mapped))))) (fun _ => rfl)))

theorem divisionSteps : Steps {} .Script [] [] divisionSource divisionSource
    (List.replicate 18 false) (roles .other divisionScript) := by
  unfold divisionSource
  iterate 3 refine .copy (same_line _ _ _ _ _ rfl) ?_
  refine .copy (fun h => notRestricted (goal := .Script) rfl (p := b) rfl rfl (.inl rfl) h.2.1) ?_
  iterate 14 refine .copy (same_line _ _ _ _ _ rfl) ?_
  exact .finish

theorem noDivisionInsert (rest : Stream) (role : SemicolonRole) :
    ¬BeforeToken {} .Script [] [a,assign,b] nlSlash rest role := by
  apply noInsertion rfl (p := b) rfl rfl (.inl rfl)
  apply (allowed_suffix (goal := .Script) (t := nlSlash) (before := [a,assign,b]) (c := {})
    (args := []) rfl rfl [hi,slash,g,dot,exec,lp,c,rp,dot,map,lp,d,rp,semi] rest).mp
  exact allowedOfParse rfl divisionScript

def callSource := [a,assign,b,plus,c,nlParen,d,plus,e,rp,dot,printName,lp,rp]

def printed : Part .LeftHandSideExpression [c,nlParen,d,plus,e,rp,dot,printName,lp,rp] :=
  chained (callMember (memberName c (letter 99 rfl) rfl)
    (arguments nlParen rfl (asAssignment (sumOf (asSum (asProduct (asPower dLeft)))
      (asProduct (asPower eLeft)))))) printName
    (longer (longer (longer (longer (letter 112 rfl) 114 rfl) 105 rfl) 110 rfl) 116 rfl) noArgs

/-- The newline before (d + e) does not split this expression statement. -/
def callScript : Parse {} .Script [] (callSource ++ [semi]) :=
  asScript (single (exprItem (setA (asAssignment (sumOf (asSum (asProduct (asPower bLeft)))
    (asProduct (asPower printed))))) (fun _ => rfl)))

theorem callSteps : Steps {} .Script [] [] callSource (callSource ++ [semi])
    (List.replicate 14 false ++ [true]) (roles .other callScript) := by
  unfold callSource
  iterate 5 refine .copy (same_line _ _ _ _ _ rfl) ?_
  refine .copy (fun h => notRestricted (goal := .Script) rfl (p := c) rfl rfl
    (.inr (.inr (.inl rfl))) h.2.1) ?_
  iterate 8 refine .copy (same_line _ _ _ _ _ rfl) ?_
  exact .eof (incomplete (by decide) rfl) rfl

theorem noCallInsert (role : SemicolonRole) :
    ¬BeforeToken {} .Script [] [a,assign,b,plus,c] nlParen
      [d,plus,e,rp,dot,printName,lp,rp,semi] role :=
  noInsertion rfl (p := c) rfl rfl (.inr (.inr (.inl rfl))) (allowedOfParse rfl callScript)

def addItem (list : Part .StatementList xs) (item : Part .StatementListItem ys) :
    Part .StatementList (xs ++ ys) := by
  intro env args rest body out next
  refine Derivation.call (part := xs ++ ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  rw [List.append_assoc]
  exact list (rest := ys ++ rest) (item .done)

def increment : Part .ExponentiationExpression [nlInc,c] := by
  intro env args rest body out next
  refine Derivation.call (part := [nlInc,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [nlInc,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [nlInc,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) (.word rfl ?_) rfl .done
  iterate 2 refine Derivation.call (part := [c]) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact cLeft .done

def incScript : Parse {} .Script [] [a,assign,b,semi,nlInc,c,semi] :=
  asScript (addItem (single (exprItem (setA (asValue bLeft)) (fun _ => rfl)))
    (exprItem (asAssignment (asSum (asProduct increment))) (fun _ => rfl)))

/-- The old path crosses [no LineTerminator here] before postfix ++. -/
theorem incSite (rest : Stream) : restrictedToken {} .Script [] [a,assign,b] nlInc rest := by
  refine ⟨.other,none,?_⟩
  refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial (.take ?_)
  iterate 3 refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .prior (part := []) ⟨.look rfl .done⟩ ?_
  refine .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (by simp) trivial ?_
  refine .prior (part := [a]) (suffix := [assign,b]) ⟨aLeft .done⟩ ?_
  refine .prior (part := [assign]) (suffix := [b]) ⟨.word rfl .done⟩ ?_
  iterate 15 refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) trivial ?_
  exact .prior (part := [b]) (suffix := []) ⟨bLeft .done⟩ (.restricted (.word rfl))

theorem incSteps : Steps {} .Script [] [] [a,assign,b,nlInc,c] [a,assign,b,semi,nlInc,c,semi]
    [false,false,false,true,false,false,true] (roles .other incScript) := by
  iterate 3 refine .copy (same_line _ _ _ _ _ rfl) ?_
  refine .insert (role := .other) (.restricted (incSite [c]) rfl) (.copy (same_line _ _ _ _ _ rfl) ?_)
  exact .eof (incomplete (by decide) rfl) rfl

def ret : Token := ⟨[114,101,116,117,114,110],false,[]⟩
def nlA : Token := ⟨[97],true,[10]⟩
def retArgs := [Argument.on .Return]

def returnBody : Parse {} .StatementList retArgs [ret,semi,nlA,plus,b,semi] := by
  refine Derivation.call (part := [ret,semi,nlA,plus,b,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [ret,semi]) (ts := [nlA,plus,b,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := [ret,semi]) (ts := [nlA,plus,b,semi]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [ret,semi]) (ts := [nlA,plus,b,semi])
      (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
      (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
      (by intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl) ?_ rfl .done
    exact Derivation.call (part := [ret,semi]) (ts := [nlA,plus,b,semi]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl (.word rfl .done)) rfl .done
  · exact exprItem (asAssignment (sumOf
      (asSum (asProduct (asPower (asLHS (memberName nlA (letter 97 rfl) rfl)))))
      (asProduct (asPower bLeft)))) (fun _ => rfl) (rest := []) .done

theorem returnSite (rest : Stream) :
    restrictedToken {} .StatementList retArgs [ret] nlA rest := by
  refine ⟨.other,some .IdentifierName,?_⟩
  iterate 2 refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
      (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
      (by intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) trivial ?_
  refine .prior (part := [ret]) (suffix := []) ⟨.word rfl .done⟩ (.restricted ?_)
  iterate 20 refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp) ?_ ?_
  · exact ⟨⟨.token (letter 97 rfl .done) .done⟩,rfl⟩
  · exact .token ⟨letter 97 rfl .done⟩

theorem returnSteps : Steps {} .StatementList retArgs [] [ret,nlA,plus,b]
    [ret,semi,nlA,plus,b,semi] [false,true,false,false,false,true] (roles .other returnBody) := by
  refine .copy (same_line _ _ _ _ _ rfl) ?_
  refine .insert (role := .other) (.restricted (returnSite _) rfl) ?_
  iterate 2 refine .copy (same_line _ _ _ _ _ rfl) ?_
  refine .eof ?_ rfl
  rintro ⟨parse⟩
  have h := punctuation parse rfl rfl
  contradiction

namespace Source
open Grammar.ParseFailure

/-- Two input characters suffice here to exclude an opening comment and
the longer division-assignment punctuator. -/
private def notDigit (q : CodePoint) : List Atom → Bool
  | .call .DecimalDigits _ :: _ => Closed {} [.DecimalDigits,.DecimalDigit] q
  | _ => false

private def excludes (excluded : List NT) (p q : CodePoint) : List Atom → Bool
  | .call nt _ :: _ => excluded.contains nt
  | .chars (x :: y :: _) :: _ => x != p.val || y != q.val
  | .chars [x] :: body => x != p.val || notDigit q body
  | .char k :: _ => !k.accepts p
  | .opt (.call nt _) :: rest => excluded.contains nt && excludes excluded p q rest
  | _ => false

private def closed (excluded : List NT) (p q : CodePoint) : Bool :=
  excluded.all fun nt => (productions {} nt).all fun r => excludes excluded p q r.rhs

private theorem impossible (certificate : closed excluded p q)
    (d : Derivation {} (productions {}) env body ts rest)
    (bad : excludes excluded p q body) (eq : ts = input (p :: q :: tail)) : False := by
  induction d with
  | @chars spelling _ body ts _ ps text next _ =>
    rw [← text] at bad
    cases ps with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        simp [input] at eq
        simp [excludes,eq.1] at bad
        unfold notDigit at bad
        split at bad <;> try contradiction
        exact Closed.noStart bad next rfl (t := ⟨[q],false,[]⟩) (tail := input tail) eq.2 rfl
      | cons y ys => simp [input] at eq; simp [excludes,eq.1,eq.2.1] at bad
  | char test _ _ =>
    simp [input] at eq
    simp [excludes,←eq.1,test] at bad
  | @skip _ _ _ _ a _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp bad).2 eq
  | @take _ a _ _ _ _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp bad).1 eq
  | call mem _ _ _ _ ih _ =>
    have all := List.all_eq_true.mp certificate _ (List.contains_iff_mem.mp bad)
    exact ih (List.all_eq_true.mp all _ mem) eq
  | _ => contradiction

private def excluded : List NT := [
  .WhiteSpace, .Comment, .HashbangComment, .HTMLCloseComment, .MultiLineComment, .SingleLineComment,
  .WhiteSpaceSequence, .SingleLineDelimitedCommentSequence, .SingleLineDelimitedComment,
  .RightBracePunctuator, .TemplateSubstitutionTail, .TemplateMiddle, .TemplateTail, .Punctuator,
  .OptionalChainingPunctuator, .OtherPunctuator, .PrivateIdentifier, .Template, .NumericLiteral,
  .StringLiteral, .NoSubstitutionTemplate, .DecimalLiteral, .DecimalBigIntegerLiteral,
  .NonDecimalIntegerLiteral, .LegacyOctalIntegerLiteral, .TemplateHead, .DecimalIntegerLiteral,
  .NonZeroDigit, .BinaryIntegerLiteral, .OctalIntegerLiteral, .HexIntegerLiteral, .DecimalDigit,
  .NonOctalDecimalIntegerLiteral]

private def divSkip := [NT.LineTerminator,.CommonToken,.IdentifierName,.IdentifierStart,
  .IdentifierStartChar,.UnicodeIDStart] ++ excluded
private def alphaSkip := [NT.LineTerminator,.RegularExpressionLiteral,.DivPunctuator] ++ excluded
private def lfSkip := [NT.CommonToken,.IdentifierName,.IdentifierStart,.IdentifierStartChar,
  .UnicodeIDStart,.RegularExpressionLiteral,.DivPunctuator] ++ excluded
private def commonGoals := [NT.InputElementDiv,.InputElementRegExp,.InputElementRegExpOrTemplateTail,
  .InputElementTemplateTail,.InputElementHashbangOrRegExp]
private def alphaGoals := commonGoals ++ [NT.CommonToken,.IdentifierName,.IdentifierStart,
  .IdentifierStartChar,.UnicodeIDStart]
private def divGoals := [NT.InputElementDiv,.InputElementTemplateTail,.DivPunctuator]
private def lfGoals := commonGoals ++ [NT.LineTerminator]
private def follow (q : CodePoint) := Closed {} [.IdentifierPart,.IdentifierPartChar,.UnicodeIDContinue] q

private def one (single : List NT) (q : CodePoint) : List Atom → Bool
  | [.call nt _] => single.contains nt
  | [.call .IdentifierName _,.call .IdentifierPart _] => single.contains .IdentifierName && follow q
  | [.chars [_]] | [.char _] => true
  | _ => false

private def exactOne (skip single : List NT) (p q : CodePoint) :=
  closed skip p q && single.all fun nt => (productions {} nt).all fun r =>
    excludes skip p q r.rhs || one single q r.rhs

private theorem short {single : List NT} (certificate : exactOne skip single p q)
    (d : Derivation {} (productions {}) env body ts rest)
    (ok : one single q body) (eq : ts = input (p :: q :: tail)) :
    rest = input (q :: tail) := by
  induction d with
  | @chars spelling _ body ts _ ps h next ih =>
    rw [← h] at ok
    cases ps with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil => cases next <;> try contradiction
               simp [input] at eq; exact eq.2
      | cons => contradiction
  | char _ next _ =>
    cases next <;> try contradiction
    simp [input] at eq
    exact eq.2
  | @call nt r env args part tail' body rest mem _ sub _ next ih _ =>
    have safe : single.contains nt := by
      unfold one at ok; split at ok <;> first | contradiction | (rename_i h;cases h)
      · exact ok
      · exact (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨no,all⟩ := Bool.and_eq_true_iff.mp certificate
    have good := List.all_eq_true.mp all _ (List.contains_iff_mem.mp safe)
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp good _ mem) with bad|shorter
    · exact False.elim (impossible no sub bad eq)
    have len := ih shorter eq
    unfold one at ok; split at ok <;> first | contradiction | (rename_i h;cases h)
    · cases next; exact len
    · obtain ⟨_,e⟩ := Bool.and_eq_true_iff.mp ok
      exact False.elim (Closed.noStart e next rfl (t := ⟨[q],false,[]⟩)
        (tail := input tail) len rfl)
  | _ => contradiction

private theorem checkedA : exactOne alphaSkip alphaGoals 97 10 := by decide +kernel
private theorem checkedR : exactOne alphaSkip alphaGoals 114 47 := by decide +kernel
private theorem checkedLF : exactOne lfSkip lfGoals 10 47 := by decide +kernel
private theorem checkedDivR : exactOne divSkip divGoals 47 114 := by decide +kernel
private theorem checkedDivG : exactOne divSkip divGoals 47 103 := by decide +kernel

private theorem noTrivia {skip : List NT} (h : closed skip p q)
    (inc : ∀ nt ∈ [NT.WhiteSpace,.LineTerminator,.Comment,.HashbangComment,.HTMLCloseComment],
      nt ∈ skip) : ¬trivia {} (p :: q :: tail) rest := by
  intro tr
  rcases tr with hit|hit|hit|hit|hit <;> obtain ⟨h'⟩ := hit <;>
    exact impossible h h' (List.contains_iff_mem.mpr (inc _ (by decide))) rfl

private theorem longest {single : List NT} {goal : Goal} (certificate : exactOne skip single p q)
    (num : NT.NumericLiteral ∈ skip) (inc : goal.nt ∈ single)
    (ok : lexical {} goal.nt (p :: q :: tail) (q :: tail)) :
    Longest {} goal (p :: q :: tail) [p] (q :: tail) := by
  refine ⟨rfl,by simp,ok,?_,?_⟩
  · rintro other ⟨d⟩
    have eq := short certificate d (List.contains_iff_mem.mpr inc) rfl
    have len := congrArg List.length eq
    simp [input] at len
    exact Nat.le_of_eq len.symm
  · rintro ⟨d⟩
    exact False.elim (impossible (Bool.and_eq_true_iff.mp certificate).1 d
      (List.contains_iff_mem.mpr num) rfl)

private theorem nameLex (goal : Goal) (lex : Name [p]) (tail : Source) :
    lexical {} goal.nt (p :: tail) tail := by
  have common : Rule.mk [] [.call .CommonToken []] .always ∈ productions {} goal.nt := by
    cases goal <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  refine ⟨Derivation.call (part := input [p]) (ts := input tail) common (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact lex .done

private theorem letters (goal : Goal) (lex : Name [p]) (cert : exactOne alphaSkip alphaGoals p q)
    (tail : Source) : Longest {} goal (p :: q :: tail) [p] (q :: tail) ∧
        ¬trivia {} (p :: q :: tail) (q :: tail) := by
  exact ⟨longest cert (by decide) (by cases goal <;> decide) (nameLex goal lex _),
    noTrivia (Bool.and_eq_true_iff.mp cert).1 (by decide)⟩

private theorem newline (goal : Goal) (tail : Source) :
    Longest {} goal (10 :: 47 :: tail) [10] (47 :: tail) ∧
    trivia {} (10 :: 47 :: tail) (47 :: tail) := by
  have lf : lexical {} .LineTerminator (10 :: 47 :: tail) (47 :: tail) := by
    exact ⟨Derivation.call (part := input [10]) (ts := input (47 :: tail)) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [10]) rfl .done) rfl .done⟩
  refine ⟨longest checkedLF (by decide) (by cases goal <;> decide) ?_,.inr (.inl lf)⟩
  obtain ⟨lf⟩ := lf
  have rule : Rule.mk [] [.call .LineTerminator []] .always ∈ productions {} goal.nt := by
    cases goal <;> exact .tail _ (.head _)
  exact ⟨Derivation.call (part := input [10]) (ts := input (47 :: tail)) rule (by simp) lf rfl .done⟩

private theorem division (goal : Goal) (div : goal = .div ∨ goal = .divOrTail)
    (cert : exactOne divSkip divGoals 47 q) (tail : Source) :
    Longest {} goal (47 :: q :: tail) [47] (q :: tail) ∧
      ¬trivia {} (47 :: q :: tail) (q :: tail) := by
  have rule : Rule.mk [] [.call .DivPunctuator []] .always ∈ productions {} goal.nt := by
    rcases div with rfl | rfl <;> exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨longest cert (by decide) (by rcases div with rfl|rfl <;> decide) ?_,
    noTrivia (Bool.and_eq_true_iff.mp cert).1 (by decide)⟩
  refine ⟨Derivation.call (part := input [47]) (ts := input (q :: tail)) rule (by simp) ?_ rfl .done⟩
  exact Derivation.call (part := input [47]) (ts := input (q :: tail)) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [47]) rfl .done) rfl .done

private theorem finalG (goal : Goal) : Longest {} goal [103] [103] [] ∧ ¬trivia {} [103] [] := by
  have closed : Closed {} alphaSkip 103 := by decide +kernel
  refine ⟨⟨rfl,by decide,nameLex goal (letter 103 rfl) [],fun _ _ => Nat.zero_le _,?_⟩,?_⟩
  · intro num
    exact False.elim (Closed.noLexical closed (by decide) num)
  · intro tr
    rcases tr with h|h|h|h|h <;> exact Closed.noLexical closed (by decide) h

private theorem contextAt (before : Grammar.Stream) :
    ∃ r tail, lexicalContext {} .Script [] before false r tail := by
  classical
  exact ⟨decide (permits {} .Script [] before .RegularExpressionLiteral),
    decide (permits {} .Script [] before .TemplateMiddle ∨ permits {} .Script [] before .TemplateTail),
    .inr ⟨decide_eq_true_iff,decide_eq_true_iff⟩⟩

/-- The actual code points a LF / r / g, including both longest-match
proofs for slash. Only the final semicolon is inserted. -/
theorem quotientSource : RefinedText {} .Script [] [97,10,47,114,47,103]
    (restoreSpans [false,false,false,false,false,true] (root quotientScript)) := by
  obtain ⟨r1,t1,h1⟩ := contextAt [a]
  obtain ⟨r2,t2,h2⟩ := contextAt [a,nlSlash]
  obtain ⟨r3,t3,h3⟩ := contextAt [a,nlSlash,r]
  obtain ⟨r4,t4,h4⟩ := contextAt [a,nlSlash,r,slash]
  obtain ⟨A,keepA⟩ := letters .initial (letter 97 rfl) checkedA [47,114,47,103]
  obtain ⟨line,skip⟩ := newline (chooseGoal false r1 t1) [114,47,103]
  obtain ⟨s1,ks1⟩ := division _ (divisionContext rfl (p := a) rfl rfl h1) checkedDivR [47,103]
  obtain ⟨R,keepR⟩ := letters (chooseGoal false r2 t2) (letter 114 rfl) checkedR [103]
  obtain ⟨s2,ks2⟩ := division _ (divisionContext rfl (p := r) rfl rfl h3) checkedDivG []
  obtain ⟨G,keepG⟩ := finalG (chooseGoal false r4 t4)
  refine .parsed (gs := [(false,false),(r1,t1),(r1,t1),(r2,t2),(r3,t3),(r4,t4)])
    (original := quot) ?_ quotientScript quotientSteps ⟨.unchanged,rfl⟩
  refine .emit (inserted := false) (marks := [false,false,false,false,true])
    (.inl rfl) (by simp) A keepA (.discard h1 line skip ?_)
  refine .emit (inserted := false) (marks := [false,false,false,true]) h1 (by simp) s1 ks1 ?_
  refine .emit (inserted := false) (marks := [false,false,true]) h2 (by simp) R keepR ?_
  refine .emit (inserted := false) (marks := [false,true]) h3 (by simp) s2 ks2 ?_
  exact .emit (inserted := false) (marks := [true]) h4 (by simp) G keepG (.eof (.inr rfl))

open Grammar.ASI.Examples.Debugger (keyword)

def regex : Token := ⟨[47,114,47,103],true,[10]⟩

def regexLex {env : Env} {rest : Stream} :
    Derivation {} (productions {}) env [.call .RegularExpressionLiteral []] (input regex.text ++ rest) rest := by
  refine Derivation.call (part := input regex.text) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine .chars (ps := [47]) (ts := input [114,47,103] ++ rest) rfl ?_
  refine Derivation.call (part := input [114]) (ts := input [47,103] ++ rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := input [114]) (ts := input [47,103] ++ rest)
      (r := ⟨[],_,.exclude _⟩) (.head _) (by simp) ?_ rfl ?_
    · refine Derivation.call (part := input [114]) (ts := input [47,103] ++ rest)
        (r := ⟨[],_,.exclude _⟩) (.head _) (by simp) ?_ rfl .done
      exact Derivation.call (part := input [114]) (ts := input [47,103] ++ rest)
        (r := ⟨[],_,.always⟩) (.head _) (by simp) (.char rfl .done) rfl .done
    · exact Derivation.call (part := []) (ts := input [47,103] ++ rest)
        (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl .done
  · refine .chars (ps := [47]) (ts := input [103] ++ rest) rfl ?_
    refine .call (part := input [103]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine .call (part := []) (ts := input [103] ++ rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl ?_
    iterate 2 refine Derivation.call (part := input [103]) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .char rfl .done

def regexMember : Part .MemberExpression [regex] := by
  intro env args rest body out next
  refine Derivation.call (part := [regex]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact Derivation.call (part := [regex]) (ts := rest)
    (r := ⟨[],[.token .RegularExpressionLiteral []],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp)
    (.token (regexLex (rest := [])) .done) rfl .done

def debuggerItem : Part .StatementListItem [keyword,semi] := by
  intro env args rest body out next
  refine Derivation.call (part := [keyword,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [keyword,semi]) (ts := rest)
    (r := ⟨[],[.call .DebuggerStatement []],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  exact Derivation.call (part := [keyword,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl .done)) rfl .done

def regexScript : Parse {} .Script [] [keyword,semi,regex,semi] :=
  asScript (addItem (single debuggerItem) (exprItem (asValue (asLHS regexMember)) (fun _ => rfl)))

theorem regexSteps : Steps {} .Script [] [] [keyword,regex] [keyword,semi,regex,semi]
    [false,true,false,true] (roles .other regexScript) := by
  refine .copy (same_line _ _ _ _ _ rfl) ?_
  refine .insert (role := .other) (.offending (Debugger.onlySemicolon (by decide)) rfl (by intro impossible; contradiction)) ?_
  exact .eof (incomplete (by decide) rfl) rfl

theorem regexAfter : permits {} .Script [] [keyword,semi] .RegularExpressionLiteral := by
  refine ⟨regex,.other,false,?_⟩
  refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial (.take ?_)
  refine .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) trivial ?_
  refine .prior (part := [keyword,semi]) (suffix := []) ⟨single debuggerItem .done⟩ ?_
  refine .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) trivial ?_
  refine .call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .prior (part := []) ⟨.look rfl .done⟩ ?_
  iterate 20 refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  exact .call (r := ⟨[],[.token .RegularExpressionLiteral []],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by simp) trivial (.token ⟨regexLex (rest := [])⟩)

theorem regexLongest (tail : Bool) :
    Longest {} (chooseGoal false true tail) regex.text regex.text [] := by
  have rule : Rule.mk [] [.call .RegularExpressionLiteral []] .always ∈
      productions {} (chooseGoal false true tail).nt := by
    cases tail <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail
  refine ⟨rfl,by decide,?_,fun _ _ => Nat.zero_le _,?_⟩
  · exact ⟨Derivation.call (part := input regex.text) (ts := []) rule (by simp) regexLex rfl .done⟩
  · rintro ⟨d⟩
    exact False.elim (impossible (Bool.and_eq_true_iff.mp checkedDivR).1 d
      (List.contains_iff_mem.mpr (by decide)) (tail := [47,103]) rfl)

theorem switched :
    ∃ gs, Lexed {} .Script [] [keyword] false [] gs [10,47,114,47,103] [regex] [true,false,true] := by
  obtain ⟨r1,t1,h1⟩ := contextAt [keyword]
  obtain ⟨r2,t2,h2⟩ := contextAt [keyword,semi]
  have no : r1 = false := Bool.eq_false_iff.mpr (fun yes =>
    Debugger.divOnly ((h1.resolve_left (by decide)).1.mp yes))
  have yes : r2 = true := (h2.resolve_left (by decide)).1.mpr regexAfter
  subst r1 r2
  obtain ⟨line,skip⟩ := newline (chooseGoal false false t1) [114,47,103]
  have div : chooseGoal false false t1 = .div ∨ chooseGoal false false t1 = .divOrTail := by
    cases t1 <;> simp [chooseGoal]
  obtain ⟨s,keep⟩ := division _ div checkedDivR [47,103]
  refine ⟨[(false,t1),(true,t2)],.discard h1 line skip ?_⟩
  refine .emit (inserted := true) (marks := [true]) h2 ?_ (regexLongest t2) ?_ (.eof (.inr rfl))
  · exact fun _ => ⟨_,_,_,_,h1,s,keep,.inr (fun _ => Debugger.onlySemicolon (by decide))⟩
  · exact noTrivia (Bool.and_eq_true_iff.mp checkedDivR).1 (by decide) (tail := [47,103])

private def identNts := [NT.IdentifierName,.IdentifierStart,.IdentifierPart,.IdentifierStartChar,
  .IdentifierPartChar,.UnicodeIDStart,.UnicodeIDContinue,.UnicodeEscapeSequence,.Hex4Digits,
  .HexDigits,.HexDigit,.CodePoint,.NumericLiteralSeparator]

private def allowedName (stop : CodePoint) : Atom → Bool
  | .call nt _ => identNts.contains nt
  | .chars ps => !ps.contains stop.val
  | .char k => !k.accepts stop
  | _ => false

private def nameCertificate (stop : CodePoint) := identNts.all fun nt =>
  (productions {} nt).all (fun r => r.rhs.all (allowedName stop))

private theorem identSeparated (cert : nameCertificate stop)
    (d : Derivation {} (productions {}) env body ts rest)
    (ok : body.all (allowedName stop)) (eq : ts = part ++ rest) : (⟨[stop],false,[]⟩ : Token) ∉ part := by
  induction d generalizing part with
  | done =>
    have e : part = [] := List.append_cancel_right eq.symm
    simp [e]
  | @chars text _ _ _ _ ps h next ih =>
    obtain ⟨front,tail⟩ := next.suffix
    rw [tail,←List.append_assoc] at eq
    rw [←List.append_cancel_right eq]
    obtain ⟨no,more⟩ := Bool.and_eq_true_iff.mp ok
    rw [← h] at no
    intro mem
    rcases List.mem_append.mp mem with pre|post
    · obtain ⟨x,mem,eq⟩ := List.mem_map.mp pre
      cases eq
      simp [allowedName] at no
      exact no stop mem rfl
    · exact ih more tail post
  | @char _ _ _ _ _ p accepted next ih =>
    obtain ⟨front,tail⟩ := next.suffix
    rw [tail,←List.cons_append] at eq
    rw [←List.append_cancel_right eq]
    obtain ⟨no,more⟩ := Bool.and_eq_true_iff.mp ok
    intro mem
    rcases List.mem_cons.mp mem with pre|post
    · cases pre; simp [allowedName,accepted] at no
    · exact ih more tail post
  | @call nt r env args chunk tail body rest member enabled sub check next inner later =>
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
    have all := List.all_eq_true.mp cert nt (List.contains_iff_mem.mp first)
    obtain ⟨front,tailEq⟩ := next.suffix
    rw [tailEq,←List.append_assoc] at eq
    rw [←List.append_cancel_right eq]
    exact fun mem => (List.mem_append.mp mem).elim (inner (List.all_eq_true.mp all r member) rfl)
      (later more tailEq)
  | _ => contradiction

private def leads (target : NT) : List Atom → Bool
  | [.call nt []] => nt == target || alphaSkip.contains nt
  | _ => false

private theorem project {p q : CodePoint} (cert : closed alphaSkip p q)
    (through : (productions {} nt).all (fun r => leads target r.rhs))
    (d : lexical {} nt (p :: q :: tail) rest) : lexical {} target (p :: q :: tail) rest := by
  obtain ⟨d⟩ := d
  generalize eq : input (p :: q :: tail) = ts at d
  cases d with
  | @call _ r _ _ _ _ _ _ mem _ sub _ next =>
    cases next
    have h := List.all_eq_true.mp through r mem
    rw [←eq] at sub
    unfold leads at h
    split at h <;> try contradiction
    rename_i nt' heq
    rw [heq] at sub
    rcases Bool.or_eq_true_iff.mp h with good|bad
    · rw [←beq_iff_eq.mp good]
      exact ⟨sub⟩
    · exact False.elim (impossible cert sub bad rfl)

private theorem wordLongest (g : Goal) (ps : Source) (cert : closed alphaSkip p q)
    (name : Name (p :: q :: ps)) (stopper : nameCertificate stop) (tail : Source) :
    Longest {} g ((p :: q :: ps) ++ (stop :: tail)) (p :: q :: ps) (stop :: tail) := by
  refine ⟨rfl,by simp,?_,?_,?_⟩
  · have common : Rule.mk [] [.call .CommonToken []] .always ∈ productions {} g.nt := by
      cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
    unfold lexical input
    rw [List.map_append]
    refine ⟨Derivation.call (part := input (p :: q :: ps)) (ts := input (stop :: tail))
      common (by simp) ?_ rfl .done⟩
    refine Derivation.call (part := input (p :: q :: ps)) (ts := input (stop :: tail))
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact name .done
  · intro other m
    have common := project (nt := g.nt) (target := .CommonToken) cert
      (by cases g <;> decide +kernel) m
    obtain ⟨d⟩ := project (target := .IdentifierName) cert (by decide +kernel) common
    obtain ⟨front,h⟩ := d.suffix
    have no := identSeparated stopper d rfl h
    change input ((p :: q :: ps) ++ (stop :: tail)) = _ at h
    simp only [input,List.map_append,List.map_cons] at h
    change (input (p :: q :: ps)) ++ input (stop :: tail) = front ++ input other at h
    rcases List.append_eq_append_iff.mp h with ⟨xs,left,right⟩|⟨xs,left,right⟩
    · cases xs with
      | nil => simpa [input] using Nat.le_of_eq (congrArg List.length right)
      | cons x xs =>
        obtain ⟨rfl,_⟩ := List.cons.inj right
        exact False.elim (no (by rw [left];simp))
    · have len := congrArg List.length right
      simp only [input,List.length_append,List.length_map,List.length_cons] at len ⊢
      omega
  · rintro ⟨d⟩
    exact False.elim (impossible cert d (List.contains_iff_mem.mpr (by decide))
      (tail := ps ++ stop :: tail) rfl)

private theorem keywordLongest (tail : Source) :
    Longest {} .initial (keyword.text ++ (10 :: tail)) keyword.text (10 :: tail) :=
  wordLongest (p := 100) (q := 101) (stop := 10) .initial [98,117,103,103,101,114]
    (by decide +kernel) Checks.ASI.SourceCheck.debuggerName (by decide +kernel) tail

/-- The same LF / r / g suffix, now following debugger. Its original
lookahead is a division punctuator. ASI allows the new statement's
regexp goal to consume all four code points in a single token. -/
theorem regexSource : RefinedText {} .Script [] (keyword.text ++ [10,47,114,47,103])
    (restoreSpans [false,true,false,true] (root regexScript)) := by
  obtain ⟨gs,suffix⟩ := switched
  have cert : closed alphaSkip 100 101 := by decide +kernel
  refine .parsed (gs := (false,false) :: gs) (original := [keyword,regex]) ?_
    regexScript regexSteps ⟨.unchanged,rfl⟩
  exact .emit (inserted := false) (marks := [true,false,true]) (.inl rfl) (by simp)
    (keywordLongest [47,114,47,103]) (noTrivia cert (by decide)
      (tail := [98,117,103,103,101,114,10,47,114,47,103])) suffix

/- For the header examples none of these lexical elements can depend
on the current choice between regexp, division or template goals. -/
private def Piece (chunk rest : Source) :=
  (∀ g : Goal, Longest {} g (chunk ++ rest) chunk rest) ∧ ¬trivia {} (chunk ++ rest) rest

private theorem wordPiece (ps : Source) (cert : closed alphaSkip p q)
    (name : Name (p :: q :: ps)) (stopper : nameCertificate stop) (tail : Source) :
    Piece (p :: q :: ps) (stop :: tail) :=
  ⟨fun g => wordLongest g ps cert name stopper tail,
   noTrivia cert (by decide) (tail := ps ++ stop :: tail)⟩

private theorem letterPiece (p q : CodePoint) (cert : exactOne alphaSkip alphaGoals p q)
    (ok : Class.accepts .idStart p) (tail : Source) : Piece [p] (q :: tail) :=
  ⟨fun g => (letters g (letter _ ok) cert tail).1,(letters .div (letter _ ok) cert tail).2⟩

private def punctSkip := [NT.LineTerminator,.RegularExpressionLiteral,.DivPunctuator,
  .IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart] ++
  excluded.filter (fun nt => nt != .Punctuator && nt != .OtherPunctuator)

private def punctGoals := commonGoals ++ [NT.CommonToken,.Punctuator,.OtherPunctuator]

private theorem punctLex (g : Goal) (p : CodePoint)
    (mem : Rule.mk [] [.chars [p.val]] .always ∈ productions {} .OtherPunctuator)
    (tail : Source) : lexical {} g.nt (p :: tail) tail := by
  have common : Rule.mk [] [.call .CommonToken []] .always ∈ productions {} g.nt := by
    cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  refine ⟨Derivation.call (part := input [p]) (ts := input tail) common (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [p]) (ts := input tail) mem (by simp)
    (.chars (ps := [p]) (ts := input tail) rfl .done) rfl .done

private theorem punctPiece (p q : CodePoint) (cert : exactOne punctSkip punctGoals p q)
    (mem : Rule.mk [] [.chars [p.val]] .always ∈ productions {} .OtherPunctuator)
    (tail : Source) : Piece [p] (q :: tail) :=
  ⟨fun g => longest cert (by decide) (by cases g <;> decide) (punctLex g p mem _),
    noTrivia (Bool.and_eq_true_iff.mp cert).1 (by decide)⟩

private theorem terminalPunctuation (p : CodePoint)
    (mem : Rule.mk [] [.chars [p.val]] .always ∈ productions {} .OtherPunctuator)
    (no : Closed {} punctSkip p) : Piece [p] [] := by
  constructor
  · intro g
    refine ⟨rfl,by simp,punctLex g p mem [],fun _ _ => Nat.zero_le _,?_⟩
    intro num
    exact False.elim (Closed.noLexical no (by decide) num)
  · intro tr
    rcases tr with h|h|h|h|h <;> exact Closed.noLexical no (by decide) h

private theorem closingPiece : Piece [41] [] :=
  terminalPunctuation 41 (.tail _ (.tail _ (.head _))) (by decide +kernel)

private def whiteSkip := lfSkip.filter (fun nt => nt != .WhiteSpace && nt != .WhiteSpaceSequence &&
  nt != .HTMLCloseComment)
private def whiteGoals := commonGoals ++ [NT.WhiteSpace,.LineTerminator,.HTMLCloseComment]

private theorem skipLine (q : CodePoint) (tail : Source) :
    (∀ g, Longest {} g (10 :: q :: tail) [10] (q :: tail)) ∧
    trivia {} (10 :: q :: tail) (q :: tail) := by
  have cert : exactOne lfSkip lfGoals 10 q := by rfl
  have lf : lexical {} .LineTerminator (10 :: q :: tail) (q :: tail) := by
    exact ⟨Derivation.call (part := input [10]) (ts := input (q :: tail)) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [10]) rfl .done) rfl .done⟩
  refine ⟨?_,.inr (.inl lf)⟩
  intro g
  refine longest cert (by decide) (by cases g <;> decide) ?_
  obtain ⟨lf⟩ := lf
  have rule : Rule.mk [] [.call .LineTerminator []] .always ∈ productions {} g.nt := by
    cases g <;> exact .tail _ (.head _)
  exact ⟨Derivation.call (part := input [10]) (ts := input (q :: tail)) rule (by simp) lf rfl .done⟩

private theorem skipSpace (q : CodePoint) (tail : Source) :
    (∀ g, Longest {} g (32 :: q :: tail) [32] (q :: tail)) ∧
    trivia {} (32 :: q :: tail) (q :: tail) := by
  have cert : exactOne whiteSkip whiteGoals 32 q := by rfl
  have ws : lexical {} .WhiteSpace (32 :: q :: tail) (q :: tail) := by
    exact ⟨Derivation.call (part := input [32]) (ts := input (q :: tail)) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) (.char rfl .done) rfl .done⟩
  refine ⟨?_,.inl ws⟩
  intro g
  refine longest cert (by decide) (by cases g <;> decide) ?_
  obtain ⟨ws⟩ := ws
  have rule : Rule.mk [] [.call .WhiteSpace []] .always ∈ productions {} g.nt := by
    cases g <;> exact .head _
  exact ⟨Derivation.call (part := input [32]) (ts := input (q :: tail)) rule (by simp) ws rfl .done⟩

private theorem get (piece : Piece chunk rest)
    (scan : Scan {} initial pending gs (chunk ++ rest) ts) :
    ∃ goals tokens, ts = ⟨chunk,containsLT pending,pending⟩ :: tokens ∧
      Scan {} false [] goals rest tokens := by
  generalize h : chunk ++ rest = src at scan
  cases scan with
  | endOfInput => exact False.elim ((piece.1 .initial).nonempty (List.append_eq_nil_iff.mp h).1)
  | discard step skip _ =>
    rw [←h] at step skip
    obtain ⟨_,rfl⟩ := step.unique (piece.1 _)
    exact False.elim (piece.2 skip)
  | emit step _ next =>
    rw [←h] at step
    obtain ⟨rfl,rfl⟩ := step.unique (piece.1 _)
    exact ⟨_,_,rfl,next⟩

private theorem skip (white : (∀ g, Longest {} g (p :: rest) [p] rest) ∧ trivia {} (p :: rest) rest)
    (scan : Scan {} initial pending gs (p :: rest) ts) :
    ∃ goals, Scan {} false (pending ++ [p]) goals rest ts := by
  cases scan with
  | discard step _ next =>
    obtain ⟨rfl,rfl⟩ := step.unique (white.1 _)
    exact ⟨_,next⟩
  | emit step keep _ =>
    obtain ⟨_,rfl⟩ := step.unique (white.1 _)
    exact False.elim (keep white.2)

/-- Source-level exclusion for `for (a; b\n)`. Initial recognition
already fails before any early-error or implementation checks. -/
theorem forFailure : Grammar.ParseFailure {} .Script [] [102,111,114,32,40,97,59,32,98,10,41] := by
  apply Grammar.ParseFailure.iff_no_tree.mpr
  rintro ⟨_,⟨⟨lex,parse,steps,_⟩⟩⟩
  have kw := wordPiece (p := 102) (q := 111) (stop := 32) [114] (by decide +kernel)
    (longer (longer (letter 102 rfl) 111 rfl) 114 rfl) (by decide +kernel) [40,97,59,32,98,10,41]
  obtain ⟨_,_,rfl,s1⟩ := get kw lex.scan
  obtain ⟨_,s2⟩ := skip (skipSpace _ _) s1
  obtain ⟨_,_,rfl,s3⟩ := get (punctPiece 40 97 (by decide +kernel)
    (.tail _ (.head _)) [59,32,98,10,41]) s2
  obtain ⟨_,_,rfl,s4⟩ := get (letterPiece 97 59 (by decide +kernel) rfl [32,98,10,41]) s3
  obtain ⟨_,_,rfl,s5⟩ := get (punctPiece 59 32 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) [98,10,41]) s4
  obtain ⟨_,s6⟩ := skip (skipSpace _ _) s5
  obtain ⟨_,_,rfl,s7⟩ := get (letterPiece 98 10 (by decide +kernel) rfl [41]) s6
  obtain ⟨_,s8⟩ := skip (skipLine _ _) s7
  obtain ⟨_,_,rfl,_⟩ := get closingPiece s8
  exact Headers.forRejected rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl parse steps

/-- Source-level exclusion for `if (a > b)\nelse c = d`, with
the same conclusion for any continuation after the space after else. -/
theorem ifFailure (tail : Source) : Grammar.ParseFailure {} .Script []
    ([105,102,32,40,97,32,62,32,98,41,10,101,108,115,101,32] ++ tail) := by
  apply Grammar.ParseFailure.iff_no_tree.mpr
  rintro ⟨_,⟨⟨lex,parse,steps,_⟩⟩⟩
  have kw := wordPiece (p := 105) (q := 102) (stop := 32) [] (by decide +kernel)
    (longer (letter 105 rfl) 102 rfl) (by decide +kernel)
    ([40,97,32,62,32,98,41,10,101,108,115,101,32] ++ tail)
  obtain ⟨_,_,rfl,s1⟩ := get kw lex.scan
  obtain ⟨_,s2⟩ := skip (skipSpace _ _) s1
  obtain ⟨_,_,rfl,s3⟩ := get (punctPiece 40 97 (by decide +kernel)
    (.tail _ (.head _)) ([32,62,32,98,41,10,101,108,115,101,32] ++ tail)) s2
  obtain ⟨_,_,rfl,s4⟩ := get (letterPiece 97 32 (by decide +kernel) rfl
    ([62,32,98,41,10,101,108,115,101,32] ++ tail)) s3
  obtain ⟨_,s5⟩ := skip (skipSpace _ _) s4
  obtain ⟨_,_,rfl,s6⟩ := get (punctPiece 62 32 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    ([98,41,10,101,108,115,101,32] ++ tail)) s5
  obtain ⟨_,s7⟩ := skip (skipSpace _ _) s6
  obtain ⟨_,_,rfl,s8⟩ := get (letterPiece 98 41 (by decide +kernel)
    rfl ([10,101,108,115,101,32] ++ tail)) s7
  obtain ⟨_,_,rfl,s9⟩ := get (punctPiece 41 10 (by decide +kernel)
    (.tail _ (.tail _ (.head _))) ([101,108,115,101,32] ++ tail)) s8
  obtain ⟨_,s10⟩ := skip (skipLine _ _) s9
  have el := wordPiece (p := 101) (q := 108) (stop := 32) [115,101] (by decide +kernel)
    (longer (longer (longer (letter 101 rfl) 108 rfl) 115 rfl) 101 rfl) (by decide +kernel) tail
  obtain ⟨_,_,rfl,_⟩ := get el s10
  exact Headers.ifRejected rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl parse steps

theorem ifElseAssignment : Grammar.ParseFailure {} .Script []
    [105,102,32,40,97,32,62,32,98,41,10,101,108,115,101,32,99,32,61,32,100] :=
  ifFailure [99,32,61,32,100]

private def Segment (nt : NT) (args : List Argument) (before : Stream) (initial : Bool)
    (pending src : Source) (tokens : Stream) (mask : List Bool) :=
  ∃ gs, Lexed {} nt args before initial pending gs src tokens mask

private theorem existsGoal (nt : NT) (args : List Argument) (before : Stream) (initial : Bool) :
    ∃ re tail, lexicalContext {} nt args before initial re tail := by
  classical
  exact ⟨decide (permits {} nt args before .RegularExpressionLiteral),
    decide (permits {} nt args before .TemplateMiddle ∨ permits {} nt args before .TemplateTail),
    .inr ⟨decide_eq_true_iff,decide_eq_true_iff⟩⟩

private theorem tokenSegment (insert : Bool) (part : Piece chunk rest)
    (next : Segment nt args (before ++ emitTokens insert ⟨chunk,containsLT pending,pending⟩)
      false [] rest tokens mask) :
    Segment nt args before initial pending (chunk ++ rest)
      (⟨chunk,containsLT pending,pending⟩ :: tokens) (emitMask insert ++ mask) := by
  obtain ⟨r,t,ctx⟩ := existsGoal nt args (whenInserted insert before) initial
  obtain ⟨gs,lex⟩ := next
  refine ⟨_,.emit ctx ?_ (part.1 _) part.2 lex⟩
  intro _
  obtain ⟨_,_,old⟩ := existsGoal nt args before initial
  exact ⟨_,_,_,_,old,part.1 _,part.2,.inl rfl⟩

private theorem lineSegment (next : Segment nt args before false [10] (q :: tail) tokens mask) :
    Segment nt args before false [] (10 :: q :: tail) tokens mask := by
  obtain ⟨_,_,ctx⟩ := existsGoal nt args before false
  obtain ⟨_,lex⟩ := next
  obtain ⟨step,skip⟩ := skipLine q tail
  exact ⟨_,.discard ctx (step _) skip lex⟩

private theorem lastLetter (p : CodePoint) (ok : Class.accepts .idStart p)
    (cert : Closed {} alphaSkip p) : Piece [p] [] := by
  refine ⟨fun g => ⟨rfl,by simp,nameLex g (letter p ok) [],fun _ _ => Nat.zero_le _,?_⟩,?_⟩
  · intro num
    exact False.elim (Closed.noLexical cert (by decide) num)
  · intro tr
    rcases tr with h|h|h|h|h <;> exact Closed.noLexical cert (by decide) h

private theorem returnLex : Segment .StatementList retArgs [] false []
    [114,101,116,117,114,110,10,97,43,98] [ret,nlA,plus,b] [false,true,false,false,false,true] := by
  have key := wordPiece (p := 114) (q := 101) (stop := 10) [116,117,114,110] (by decide +kernel)
    (longer (longer (longer (longer (longer (letter 114 rfl) 101 rfl)
      116 rfl) 117 rfl) 114 rfl) 110 rfl) (by decide +kernel) [97,43,98]
  refine tokenSegment false key (mask := [true,false,false,false,true]) ?_
  refine lineSegment (q := 97) (tail := [43,98]) ?_
  refine tokenSegment true (letterPiece 97 43 (by decide +kernel) rfl [98])
    (mask := [false,false,true]) ?_
  refine tokenSegment false (punctPiece 43 98 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) []) (mask := [false,true]) ?_
  exact tokenSegment false (lastLetter 98 rfl (by decide +kernel)) (mask := [true]) ⟨[],.eof (.inr rfl)⟩

/-- Return is enabled by the surrounding function statement list.
Both the restricted site and the final end-of-input insertion occur
in the parse of the actual code points. -/
theorem returnSource : RefinedText {} .StatementList retArgs [114,101,116,117,114,110,10,97,43,98]
    (restoreSpans [false,true,false,false,false,true] (root returnBody)) := by
  obtain ⟨_,lex⟩ := returnLex
  exact .parsed lex returnBody returnSteps ⟨.unchanged,rfl⟩

private def twice : List Atom → Bool
  | [.call nt _] => punctGoals.contains nt
  | [.chars ps] => ps.length ≤ 2
  | _ => false

private theorem plusClosure : closed punctSkip 43 43 ∧ punctGoals.all
    (fun nt => (productions {} nt).all (fun r => excludes punctSkip 43 43 r.rhs || twice r.rhs)) :=
  by decide +kernel

private theorem plusBound (d : Derivation {} (productions {}) env body ts rest)
    (short : twice body) (eq : ts = input (43 :: 43 :: tail)) :
    ts.length ≤ rest.length + 2 := by
  induction d with
  | @chars text _ body _ _ ps h next _ =>
    cases body <;> try contradiction
    cases next
    rw [← h] at short
    simp [twice] at short
    simp [input,Nat.add_comm,short]
  | call mem _ sub _ next ih _ =>
    cases next <;> try contradiction
    have all := List.all_eq_true.mp plusClosure.2 _ (List.contains_iff_mem.mp short)
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all _ mem) with bad|ok
    · exact False.elim (impossible plusClosure.1 sub bad eq)
    · exact ih ok eq
  | _ => contradiction

private theorem incrementPiece (tail : Source) : Piece [43,43] tail := by
  refine ⟨?_,noTrivia plusClosure.1 (by decide)⟩
  intro g
  refine ⟨rfl,by decide,?_,?_,?_⟩
  · have common : Rule.mk [] [.call .CommonToken []] .always ∈ productions {} g.nt := by
      cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
    refine ⟨Derivation.call (part := input [43,43]) (ts := input tail) common (by simp) ?_ rfl .done⟩
    refine Derivation.call (part := input [43,43]) (ts := input tail) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [43,43]) (ts := input tail) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [43,43]) (ts := input tail)
      (r := ⟨[],[.chars [43,43]],.always⟩)
      (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
      (by simp) (.chars (ps := [43,43]) (ts := input tail) rfl .done) rfl .done
  · rintro other ⟨d⟩
    have h := plusBound d (by cases g <;> decide) (tail := tail) rfl
    simp [input] at h
    exact h
  · rintro ⟨d⟩
    exact False.elim (impossible plusClosure.1 d (List.contains_iff_mem.mpr (by decide)) (tail := tail) rfl)

private theorem incLex : Segment .Script [] [] true [] [97,61,98,10,43,43,99]
    [a,assign,b,nlInc,c] [false,false,false,true,false,false,true] := by
  refine tokenSegment false (letterPiece 97 61 (by decide +kernel) rfl [98,10,43,43,99])
    (mask := [false,false,true,false,false,true]) ?_
  refine tokenSegment false (punctPiece 61 98 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) [10,43,43,99])
    (mask := [false,true,false,false,true]) ?_
  refine tokenSegment false (letterPiece 98 10 (by decide +kernel) rfl [43,43,99])
    (mask := [true,false,false,true]) ?_
  refine lineSegment (q := 43) (tail := [43,99]) ?_
  refine tokenSegment true (incrementPiece [99]) (mask := [false,true]) ?_
  exact tokenSegment false (lastLetter 99 rfl (by decide +kernel)) (mask := [true]) ⟨[],.eof (.inr rfl)⟩

theorem incrementSource : RefinedText {} .Script [] [97,61,98,10,43,43,99]
    (restoreSpans [false,false,false,true,false,false,true] (root incScript)) := by
  obtain ⟨_,lex⟩ := incLex
  exact .parsed lex incScript incSteps ⟨.unchanged,rfl⟩

private theorem copySegment (part : Piece chunk rest)
    (next : Segment nt args (before ++ [⟨chunk,containsLT pending,pending⟩]) false []
      rest tokens mask) :
    Segment nt args before initial pending (chunk ++ rest)
      (⟨chunk,containsLT pending,pending⟩ :: tokens) (false :: mask) :=
  tokenSegment false part next

private theorem callLex : Segment .Script [] [] true []
    [97,61,98,43,99,10,40,100,43,101,41,46,112,114,105,110,116,40,41] callSource
    (List.replicate 14 false ++ [true]) := by
  refine copySegment (letterPiece 97 61 (by decide +kernel) rfl
    [98,43,99,10,40,100,43,101,41,46,112,114,105,110,116,40,41]) ?_
  refine copySegment (punctPiece 61 98 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    [43,99,10,40,100,43,101,41,46,112,114,105,110,116,40,41]) ?_
  refine copySegment (letterPiece 98 43 (by decide +kernel) rfl
    [99,10,40,100,43,101,41,46,112,114,105,110,116,40,41]) ?_
  refine copySegment (punctPiece 43 99 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    [10,40,100,43,101,41,46,112,114,105,110,116,40,41]) ?_
  refine copySegment (letterPiece 99 10 (by decide +kernel) rfl
    [40,100,43,101,41,46,112,114,105,110,116,40,41]) ?_
  refine lineSegment (q := 40) (tail := [100,43,101,41,46,112,114,105,110,116,40,41]) ?_
  refine copySegment (punctPiece 40 100 (by decide +kernel) (.tail _ (.head _))
    [43,101,41,46,112,114,105,110,116,40,41]) ?_
  refine copySegment (letterPiece 100 43 (by decide +kernel) rfl
    [101,41,46,112,114,105,110,116,40,41]) ?_
  refine copySegment (punctPiece 43 101 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    [41,46,112,114,105,110,116,40,41]) ?_
  refine copySegment (letterPiece 101 41 (by decide +kernel) rfl
    [46,112,114,105,110,116,40,41]) ?_
  refine copySegment (punctPiece 41 46 (by decide +kernel) (.tail _ (.tail _ (.head _)))
    [112,114,105,110,116,40,41]) ?_
  refine copySegment (punctPiece 46 112 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    [114,105,110,116,40,41]) ?_
  refine copySegment (wordPiece (p := 112) (q := 114) (stop := 40) [105,110,116]
    (by decide +kernel)
    (longer (longer (longer (longer (letter 112 rfl) 114 rfl) 105 rfl) 110 rfl) 116 rfl)
    (by decide +kernel) [41]) ?_
  refine copySegment (punctPiece 40 41 (by decide +kernel) (.tail _ (.head _)) []) ?_
  exact copySegment closingPiece ⟨[],.eof (.inr rfl)⟩

private def callParse {args : List Argument} (fn : Part .MemberExpression xs)
    (arguments : Part .Arguments ys) : Parse {} .CallMemberExpression args (xs ++ ys) := by
  rw [←List.append_nil (xs ++ ys)]
  refine Derivation.call (part := xs ++ ys) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  rw [List.append_assoc]
  exact fn (rest := ys ++ []) (arguments .done)

private def sumCall {args : List Argument} :
    Parse {} .CallMemberExpression args [c,nlParen,d,plus,e,rp] :=
  callParse (memberName c (letter 99 rfl) rfl)
    (arguments nlParen rfl (asAssignment (sumOf (asSum (asProduct (asPower dLeft)))
      (asProduct (asPower eLeft)))))

private theorem wrapFirst {nt : NT} {span : Stream} {env : Env}
    {x y : Node} {tail : List Node} (h : Refines {} x y) :
    Refines {} (.production nt span env (x :: tail)) (.production nt span env (y :: tail)) := by
  refine .production (.cons h ?_)
  induction tail with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .unchanged ih

private theorem wrapThird {nt : NT} {span : Stream} {env : Env}
    {x y f g : Node} (h : Refines {} x y) :
    Refines {} (.production nt span env [f,g,x]) (.production nt span env [f,g,y]) :=
  .production (.cons .unchanged (.cons .unchanged (.cons h .nil)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem callSourceText :
    ∃ tree, RefinedText {} .Script []
      [97,61,98,43,99,10,40,100,43,101,41,46,112,114,105,110,116,40,41] tree := by
  obtain ⟨_,lex⟩ := callLex
  refine' ⟨_,.parsed lex callScript callSteps ⟨?_,?_⟩⟩
  rotate_left
  · iterate 7 apply wrapFirst
    apply wrapThird
    iterate 11 apply wrapFirst
    apply wrapThird
    iterate 7 apply wrapFirst
    exact .callMember _ rfl sumCall .unchanged
  · rfl

private theorem slashSegment (cert : exactOne divSkip divGoals 47 q)
    (prev : Operand p) (last : before.getLast? = some p)
    (next : Segment .Script [] (before ++ [⟨[47],containsLT pending,pending⟩]) false []
      (q :: tail) tokens mask) :
    Segment .Script [] before false pending (47 :: q :: tail)
      (⟨[47],containsLT pending,pending⟩ :: tokens) (false :: mask) := by
  obtain ⟨_,_,ctx⟩ := contextAt before
  obtain ⟨step,keep⟩ := division _ (divisionContext rfl prev last ctx) cert tail
  obtain ⟨gs,lex⟩ := next
  exact ⟨_,.emit (inserted := false) ctx (by simp) step keep lex⟩

def divisionPoints : Source := [97,61,98,10,47,104,105,47,103,46,101,120,101,99,40,99,
  41,46,109,97,112,40,100,41,59]

set_option maxHeartbeats 1500000 in
private theorem divisionLex : Segment .Script [] [] true [] divisionPoints divisionSource
    (List.replicate 18 false) := by
  refine copySegment (letterPiece 97 61 (by decide +kernel) rfl
    [98,10,47,104,105,47,103,46,101,120,101,99,40,99,41,46,109,97,112,40,100,41,59]) ?_
  refine copySegment (punctPiece 61 98 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    [10,47,104,105,47,103,46,101,120,101,99,40,99,41,46,109,97,112,40,100,41,59]) ?_
  refine copySegment (letterPiece 98 10 (by decide +kernel) rfl
    [47,104,105,47,103,46,101,120,101,99,40,99,41,46,109,97,112,40,100,41,59]) ?_
  refine lineSegment (q := 47) (tail := [104,105,47,103,46,101,120,101,99,40,99,41,46,109,97,112,40,100,41,59]) ?_
  refine slashSegment (q := 104) (p := b) (by decide +kernel) rfl rfl ?_
  refine copySegment (wordPiece (p := 104) (q := 105) (stop := 47) [] (by decide +kernel)
    (longer (letter 104 rfl) 105 rfl) (by decide +kernel)
    [103,46,101,120,101,99,40,99,41,46,109,97,112,40,100,41,59]) ?_
  refine slashSegment (q := 103) (p := hi) (by decide +kernel) rfl rfl ?_
  refine copySegment (letterPiece 103 46 (by decide +kernel) rfl
    [101,120,101,99,40,99,41,46,109,97,112,40,100,41,59]) ?_
  refine copySegment (punctPiece 46 101 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    [120,101,99,40,99,41,46,109,97,112,40,100,41,59]) ?_
  refine copySegment (wordPiece (p := 101) (q := 120) (stop := 40) [101,99] (by decide +kernel)
    (longer (longer (longer (letter 101 rfl) 120 rfl) 101 rfl) 99 rfl)
    (by decide +kernel) [99,41,46,109,97,112,40,100,41,59]) ?_
  refine copySegment (punctPiece 40 99 (by decide +kernel)
    (.tail _ (.head _)) [41,46,109,97,112,40,100,41,59]) ?_
  refine copySegment (letterPiece 99 41 (by decide +kernel) rfl
    [46,109,97,112,40,100,41,59]) ?_
  refine copySegment (punctPiece 41 46 (by decide +kernel)
    (.tail _ (.tail _ (.head _))) [109,97,112,40,100,41,59]) ?_
  refine copySegment (punctPiece 46 109 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    [97,112,40,100,41,59]) ?_
  refine copySegment (wordPiece (p := 109) (q := 97) (stop := 40) [112] (by decide +kernel)
    (longer (longer (letter 109 rfl) 97 rfl) 112 rfl) (by decide +kernel) [100,41,59]) ?_
  refine copySegment (punctPiece 40 100 (by decide +kernel) (.tail _ (.head _)) [41,59]) ?_
  refine copySegment (letterPiece 100 41 (by decide +kernel) rfl [59]) ?_
  refine copySegment (punctPiece 41 59 (by decide +kernel) (.tail _ (.tail _ (.head _))) []) ?_
  exact copySegment (terminalPunctuation 59
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by decide +kernel))
    ⟨[],.eof (.inl rfl)⟩

private def execCall {args : List Argument} :
    Parse {} .CallMemberExpression args [g,dot,exec,lp,c,rp] :=
  callParse (memberProperty (memberName g (letter 103 rfl) rfl)
    exec (longer (longer (longer (letter 101 rfl) 120 rfl) 101 rfl) 99 rfl))
      (arguments lp rfl (asValue cLeft))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem divisionSourceText :
    ∃ tree, RefinedText {} .Script [] divisionPoints tree := by
  obtain ⟨_,lex⟩ := divisionLex
  refine' ⟨_,.parsed lex divisionScript divisionSteps ⟨?_,?_⟩⟩
  rotate_left
  · iterate 7 apply wrapFirst
    apply wrapThird
    iterate 12 apply wrapFirst
    apply wrapThird
    iterate 6 apply wrapFirst
    exact .callMember _ rfl execCall .unchanged
  · rfl

/- Remaining continuation classes in §12.10.3.1. -/
def nextOpen : Token := ⟨[91],true,[10]⟩
def square : Token := ⟨[93],false,[]⟩
def template : Token := ⟨[96,96],true,[10]⟩
def nextPlus : Token := ⟨[43],true,[10]⟩
def nextMinus : Token := ⟨[45],true,[10]⟩

private def indexMember : Part .MemberExpression [a,nextOpen,b,square] := by
  intro env args rest body out next
  refine Derivation.call (part := [a,nextOpen,b,square]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  refine memberName a (letter 97 rfl) rfl (rest := nextOpen :: b :: square :: rest) (.word rfl ?_)
  refine .call (part := [b]) (ts := square :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact asValue bLeft .done

private def templateLex {env : Env} :
    Derivation {} (productions {}) env [.call .NoSubstitutionTemplate []] (input [96,96]) [] :=
  .call (part := input [96,96]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [96]) (ts := input [96]) rfl
      (.skip (.chars (ps := [96]) rfl .done))) rfl .done

private def tagMember : Part .MemberExpression [a,template] := by
  intro env args rest body out next
  refine Derivation.call (part := [a,template]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl next
  refine memberName a (letter 97 rfl) rfl (rest := template :: rest) ?_
  exact .call (part := [template]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token templateLex .done) rfl .done

private def binary (op : Token) (h : op.text = [43] ∨ op.text = [45]) :
    Part .AdditiveExpression [a,op,b] := by
  have rule : Rule.mk [] [.call .AdditiveExpression [.pass .Yield,.pass .Await],
      .word (op.text.map Fin.val),.call .MultiplicativeExpression [.pass .Yield,.pass .Await]]
      .always ∈ productions {} .AdditiveExpression := by
    rcases h with h|h <;> rw [h]
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
  intro env args rest body out next
  refine Derivation.call (part := [a,op,b]) (ts := rest) rule (by simp) ?_ rfl next
  exact asSum (asProduct (asPower aLeft)) (rest := op :: b :: rest)
    (.word rfl (asProduct (asPower bLeft) .done))

def indexing : Parse {} .Script [] [a,nextOpen,b,square,semi] :=
  asScript (single (exprItem (asValue (asLHS indexMember)) (fun _ => rfl)))

def tagged : Parse {} .Script [] [a,template,semi] :=
  asScript (single (exprItem (asValue (asLHS tagMember)) (fun _ => rfl)))

def addition : Parse {} .Script [] [a,nextPlus,b,semi] :=
  asScript (single (exprItem (asAssignment (binary nextPlus (.inl rfl))) (fun _ => rfl)))

def subtraction : Parse {} .Script [] [a,nextMinus,b,semi] :=
  asScript (single (exprItem (asAssignment (binary nextMinus (.inr rfl))) (fun _ => rfl)))

private theorem tagPiece : Piece [96,96] [] := by
  have no : Closed {} [NT.WhiteSpace,.LineTerminator,.Comment,.SingleLineComment,.MultiLineComment,
      .HashbangComment,.HTMLCloseComment,.NumericLiteral,.DecimalLiteral,.DecimalIntegerLiteral,
      .DecimalDigit,.DecimalBigIntegerLiteral,.NonZeroDigit,.NonDecimalIntegerLiteral,
      .BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,.LegacyOctalIntegerLiteral,
      .NonOctalDecimalIntegerLiteral] 96 := by decide +kernel
  constructor
  · intro g
    refine ⟨rfl,by decide,?_,fun _ _ => Nat.zero_le _,?_⟩
    · have common : Rule.mk [] [.call .CommonToken []] .always ∈ productions {} g.nt := by
        cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
      refine ⟨Derivation.call (part := input [96,96]) (ts := []) common (by simp) ?_ rfl .done⟩
      refine Derivation.call (part := input [96,96]) (ts := [])
        (r := ⟨[],[.call .Template []],.always⟩)
        (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
      exact Derivation.call (part := input [96,96]) (ts := []) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) templateLex rfl .done
    · intro num
      exact False.elim (Closed.noLexical no (by decide) num)
  · intro tr
    rcases tr with h|h|h|h|h <;> exact Closed.noLexical no (by decide) h

theorem indexSource : RefinedText {} .Script [] [97,10,91,98,93]
    (restoreSpans [false,false,false,false,true] (root indexing)) := by
  have lex : Segment .Script [] [] true [] [97,10,91,98,93] [a,nextOpen,b,square]
      [false,false,false,false,true] := by
    refine copySegment (letterPiece 97 10 checkedA rfl [91,98,93]) ?_
    refine lineSegment (q := 91) (tail := [98,93]) ?_
    refine copySegment (punctPiece 91 98 (by decide +kernel)
      (.tail _ (.tail _ (.tail _ (.head _)))) [93]) ?_
    refine copySegment (letterPiece 98 93 (by decide +kernel) rfl []) ?_
    exact copySegment (terminalPunctuation 93
      (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by decide +kernel))
      ⟨[],.eof (.inr rfl)⟩
  obtain ⟨_,lex⟩ := lex
  refine .parsed lex indexing ?_ ⟨.unchanged,rfl⟩
  refine .copy (same_line _ _ _ _ _ rfl) (.copy ?_ ?_)
  · exact fun h => notRestricted (goal := .Script) rfl (p := a) rfl rfl
      (.inr (.inr (.inr (.inl rfl)))) h.2.1
  · iterate 2 refine .copy (same_line _ _ _ _ _ rfl) ?_
    exact .eof (incomplete (by decide) rfl) rfl

theorem tagSource : RefinedText {} .Script [] [97,10,96,96]
    (restoreSpans [false,false,true] (root tagged)) := by
  have lex : Segment .Script [] [] true [] [97,10,96,96] [a,template] [false,false,true] := by
    refine copySegment (letterPiece 97 10 checkedA rfl [96,96]) ?_
    refine lineSegment (q := 96) (tail := [96]) ?_
    exact copySegment tagPiece ⟨[],.eof (.inr rfl)⟩
  obtain ⟨_,lex⟩ := lex
  refine .parsed lex tagged ?_ ⟨.unchanged,rfl⟩
  refine .copy (same_line _ _ _ _ _ rfl) (.copy ?_ ?_)
  · have start : Continuation template := by
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨[96],rfl⟩)))))
    exact fun h => notRestricted (goal := .Script) rfl (p := a) rfl rfl start h.2.1
  · exact .eof (incomplete (by decide) rfl) rfl

private theorem signLex (p : CodePoint) (part : Piece [p] [98]) :
    Segment .Script [] [] true [] [97,10,p,98] [a,⟨[p],true,[10]⟩,b]
      [false,false,false,true] := by
  refine copySegment (letterPiece 97 10 checkedA rfl [p,98]) ?_
  refine lineSegment (q := p) (tail := [98]) ?_
  refine copySegment part ?_
  exact copySegment (lastLetter 98 rfl (by decide +kernel)) ⟨[],.eof (.inr rfl)⟩

theorem plusSource : RefinedText {} .Script [] [97,10,43,98]
    (restoreSpans [false,false,false,true] (root addition)) := by
  obtain ⟨_,lex⟩ := signLex 43 (punctPiece 43 98 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) [])
  refine .parsed lex addition ?_ ⟨.unchanged,rfl⟩
  refine .copy (same_line _ _ _ _ _ rfl) (.copy ?_ (.copy (same_line _ _ _ _ _ rfl) ?_))
  · exact fun h => notRestricted (goal := .Script) rfl (p := a) rfl rfl
      (.inr (.inr (.inr (.inr (.inl rfl))))) h.2.1
  · exact .eof (incomplete (by decide) rfl) rfl

theorem minusSource : RefinedText {} .Script [] [97,10,45,98]
    (restoreSpans [false,false,false,true] (root subtraction)) := by
  obtain ⟨_,lex⟩ := signLex 45 (punctPiece 45 98 (by decide +kernel)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) [])
  refine .parsed lex subtraction ?_ ⟨.unchanged,rfl⟩
  refine .copy (same_line _ _ _ _ _ rfl) (.copy ?_ (.copy (same_line _ _ _ _ _ rfl) ?_))
  · exact fun h => notRestricted (goal := .Script) rfl (p := a) rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) h.2.1
  · exact .eof (incomplete (by decide) rfl) rfl

end Source

namespace Blocks
open Grammar.JSONScript.Lexical

private theorem withSemi (clean : Clean before) (inserted : Bool) :
    Clean (whenInserted inserted before) := by
  cases inserted with
  | false => exact clean
  | true => exact clean_cons clean (t := semi) ⟨59,[],rfl,by decide⟩

private theorem scanner {first : Bool} (clean : Clean before)
    (ctx : lexicalContext {} .Script [] before first re tail)
    (start : Starter chunk) (step : Longest {} (goal first) (chunk ++ rest) chunk rest) :
    Longest {} (chooseGoal first re tail) (chunk ++ rest) chunk rest := by
  cases first with
  | true => exact step
  | false =>
    obtain ⟨r,h⟩ := context clean
    rw [lexicalContext.unique ctx h]
    exact recontextualize start step r

private theorem forced {first : Bool} (clean : Clean before)
    (element : Emitted first chunk rest)
    (lex : Lexed {} .Script [] before first pending gs (chunk ++ rest) tokens mask) :
    ∃ next goals xs marks, tokens = tok pending chunk :: xs ∧ Clean next ∧
      Lexed {} .Script [] next false [] goals rest xs marks := by
  generalize eq : chunk ++ rest = src at lex
  cases lex with
  | eof => exact False.elim (element.longest.nonempty (List.append_eq_nil_iff.mp eq).1)
  | discard ctx step trivia _ =>
    rw [←eq] at step trivia
    obtain ⟨_,rfl⟩ := step.unique (scanner clean ctx element.starter element.longest)
    exact False.elim (element.token trivia)
  | @emit inserted _ _ _ _ _ _ _ _ _ _ _ ctx _ step _ next =>
    rw [←eq] at step
    obtain ⟨rfl,rfl⟩ := step.unique (scanner (withSemi clean _) ctx element.starter element.longest)
    refine ⟨_,_,_,_,rfl,?_,next⟩
    cases inserted with
    | false => exact clean_cons clean element.starter
    | true =>
      rw [show emitTokens true _ = [semi] ++ [_] by rfl,←List.append_assoc]
      exact clean_cons (withSemi clean true) element.starter

private theorem skipped (clean : Clean before)
    (start : Starter chunk) (piece : Longest {} .div (chunk ++ rest) chunk rest)
    (tr : trivia {} (chunk ++ rest) rest)
    (lex : Lexed {} .Script [] before false pending gs (chunk ++ rest) tokens mask) :
    ∃ goals, Lexed {} .Script [] before false (pending ++ chunk) goals rest tokens mask := by
  generalize eq : chunk ++ rest = src at lex
  cases lex with
  | eof => exact False.elim (piece.nonempty (List.append_eq_nil_iff.mp eq).1)
  | discard ctx step _ next =>
    rw [←eq] at step
    obtain ⟨rfl,rfl⟩ := step.unique (scanner clean ctx start piece)
    exact ⟨_,next⟩
  | emit ctx _ step keep _ =>
    rw [←eq] at step keep
    obtain ⟨_,rfl⟩ := step.unique (scanner (withSemi clean _) ctx start piece)
    exact False.elim (keep tr)

private theorem digit (p : CodePoint) (bound : 49 ≤ p.val ∧ p.val ≤ 57) (sep : Separated rest) :
    Emitted false [p] rest :=
  (number_step [p] (.positive (ds := []) bound (by simp [DecimalMV.Valid]) (.whole .absent)) sep).2

private theorem opening (rest : Source) : Emitted true [123] rest :=
  mark (i := 0) (by decide) rfl (by decide) (by decide) (by intro h;contradiction) true

/-- Exact source rejection. The proof quantifies over every insertion
mask and every lexical context, including those changed by an earlier
hypothetical insertion. The input after the closing brace is arbitrary. -/
theorem blockRejected (tail : Source) :
    Grammar.ParseFailure {} .Script [] (123 :: 32 :: 49 :: 32 :: 50 :: 32 :: 125 :: tail) := by
  apply Grammar.ParseFailure.iff_no_tree.mpr
  rintro ⟨_,⟨⟨lex,parse,steps,_⟩⟩⟩
  obtain ⟨_,_,_,_,rfl,c1,l1⟩ := forced (before := []) (by simp [Clean])
    (opening (32 :: 49 :: 32 :: 50 :: 32 :: 125 :: tail)) lex
  obtain ⟨s1,t1⟩ := whitespace (p := 32) (by decide) (49 :: 32 :: 50 :: 32 :: 125 :: tail)
  obtain ⟨_,l2⟩ := skipped c1 (chunk := [32]) ⟨32,[],rfl,by decide⟩ s1 t1 l1
  obtain ⟨_,_,_,_,rfl,c2,l3⟩ := forced c1 (digit 49 (by decide)
    ⟨32,50 :: 32 :: 125 :: tail,rfl,by decide⟩) l2
  obtain ⟨s2,t2⟩ := whitespace (p := 32) (by decide) (50 :: 32 :: 125 :: tail)
  obtain ⟨_,l4⟩ := skipped c2 (chunk := [32]) ⟨32,[],rfl,by decide⟩ s2 t2 l3
  obtain ⟨_,_,_,_,rfl,_,_⟩ := forced c2 (digit 50 (by decide) ⟨32,125 :: tail,rfl,by decide⟩) l4
  exact Block.rejected rfl rfl rfl rfl rfl rfl parse steps

def lb := tok [] [123]
def rb := tok [32] [125]
def one := tok [32] [49]
def two := tok [10] [50]
def three := tok [32] [51]

private def number (pending : Source) (p : CodePoint)
    (alt : Rule.mk [] [.chars [p.val]] .always ∈ productions {} .DecimalDigit) :
    Part .AssignmentExpression [tok pending [p]] := by
  refine asValue (asLHS ?_)
  intro env args rest body out next
  refine Derivation.call (part := [tok pending [p]]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2 refine Derivation.call (part := [tok pending [p]]) (ts := rest) (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine .token ?_ .done
  refine .call (part := input [p]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine .call (part := input [p]) (ts := []) (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _)))
    (by simp) ?_ rfl .done
  refine .call (part := input [p]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  exact .call (part := input [p]) (ts := []) alt (by simp) (.chars (ps := [p]) rfl .done) rfl .done

def nested : Part .StatementListItem [lb,one,semi,two,semi,rb] := by
  intro env args rest body out next
  refine Derivation.call (part := [lb,one,semi,two,semi,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 3 refine Derivation.call (part := [lb,one,semi,two,semi,rb]) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine .word rfl (.take ?_)
  exact addItem (Checks.ASIExamples.single (exprItem
    (number [32] 49 (.tail _ (.head _))) (fun _ => rfl)))
    (exprItem (number [10] 50 (.tail _ (.tail _ (.head _)))) (fun _ => rfl))
      (rest := rb :: rest) (.word rfl .done)

def script : Parse {} .Script [] [lb,one,semi,two,semi,rb,three,semi] :=
  asScript (addItem (Checks.ASIExamples.single nested)
    (exprItem (number [32] 51 (.tail _ (.tail _ (.tail _ (.head _))))) (fun _ => rfl)))

theorem steps : Steps {} .Script [] [] [lb,one,two,rb,three]
    [lb,one,semi,two,semi,rb,three,semi] [false,false,true,false,true,false,false,true]
    (roles .other script) := by
  iterate 2 refine .copy (same_line _ _ _ _ _ rfl) ?_
  refine .insert (role := .other) (.offending (Block.secondOffends rfl rfl rfl) rfl (by intro impossible; contradiction)) ?_
  refine .insert (role := .other) (.offending (Block.braceOffends rfl rfl rfl rfl) rfl (by intro impossible; contradiction)) ?_
  exact .copy (same_line _ _ _ _ _ rfl) (.eof (incomplete (by decide) rfl) rfl)

private theorem emit (clean : Clean before) (element : Emitted false chunk rest)
    (insert : Bool)
    (more : ∃ gs, Lexed {} .Script []
      (before ++ emitTokens insert (tok pending chunk)) false [] gs rest tokens mask) :
    ∃ gs, Lexed {} .Script [] before false pending gs (chunk ++ rest)
      (tok pending chunk :: tokens) (emitMask insert ++ mask) := by
  obtain ⟨r,ctx⟩ := context (withSemi clean insert)
  obtain ⟨gs,next⟩ := more
  refine ⟨_,.emit ctx ?_ (recontextualize element.starter element.longest r) element.token next⟩
  intro _
  obtain ⟨pre,original⟩ := context clean
  exact ⟨_,_,_,_,original,recontextualize element.starter element.longest pre,element.token,.inl rfl⟩

private theorem discard (clean : Clean before) (wp : p = (10 : CodePoint) ∨ p = 32)
    (more : ∃ gs, Lexed {} .Script [] before false (pending ++ [p]) gs rest tokens mask) :
    ∃ gs, Lexed {} .Script [] before false pending gs (p :: rest) tokens mask := by
  obtain ⟨r,ctx⟩ := context clean
  have st : Starter [p] := ⟨p,[],rfl,by rcases wp with rfl|rfl <;> decide⟩
  obtain ⟨step,tr⟩ := whitespace (p := p) (by rcases wp with rfl|rfl <;> decide) rest
  obtain ⟨gs,next⟩ := more
  exact ⟨_,.discard ctx (recontextualize st step r) tr next⟩

private theorem scan :
    ∃ gs, Lexed {} .Script [] [] true [] gs [123,32,49,10,50,32,125,32,51,10]
      [lb,one,two,rb,three] [false,false,true,false,true,false,false,true] := by
  have start : Clean [lb] := clean_cons (xs := []) (by simp [Clean]) ⟨123,[],rfl,by decide⟩
  have second : Clean [lb,one] := clean_cons start (t := one) ⟨49,[],rfl,by decide⟩
  have third : Clean [lb,one,semi,two] :=
    clean_cons (withSemi second true) (t := two) ⟨50,[],rfl,by decide⟩
  have fourth : Clean [lb,one,semi,two,semi,rb] :=
    clean_cons (withSemi third true) (t := rb) ⟨125,[],rfl,by decide⟩
  have final : Clean [lb,one,semi,two,semi,rb,three] :=
    clean_cons fourth (t := three) ⟨51,[],rfl,by decide⟩
  have endTok := discard final (p := 10) (.inl rfl) (pending := []) (rest := []) (tokens := [])
    (mask := [true]) ⟨[],.eof (.inr rfl)⟩
  have t3 := emit fourth (digit 51 (by decide) ⟨10,[],rfl,by decide⟩) false (pending := [32]) endTok
  have s3 := discard fourth (p := 32) (.inr rfl) (pending := []) t3
  have r := emit third (right_brace [32,51,10]) true (pending := [32]) s3
  have sr := discard third (p := 32) (.inr rfl) (pending := []) r
  have t2 := emit second (digit 50 (by decide) ⟨32,[125,32,51,10],rfl,by decide⟩) true (pending := [10]) sr
  have s2 := discard second (p := 10) (.inl rfl) (pending := []) t2
  have t1 := emit start (digit 49 (by decide) ⟨10,[50,32,125,32,51,10],rfl,by decide⟩) false (pending := [32]) s2
  obtain ⟨goals,next⟩ := discard start (p := 32) (.inr rfl) (pending := []) t1
  have left := opening [32,49,10,50,32,125,32,51,10]
  exact ⟨(false,false) :: goals,.emit (inserted := false)
    (marks := [false,true,false,true,false,false,true])
    (.inl rfl) (by simp) left.longest left.token next⟩

theorem accepted : RefinedText {} .Script [] [123,32,49,10,50,32,125,32,51,10]
    (restoreSpans [false,false,true,false,true,false,false,true] (root script)) := by
  obtain ⟨_,lex⟩ := scan
  exact .parsed lex script steps ⟨.unchanged,rfl⟩

end Blocks
end Checks.ASIExamples
