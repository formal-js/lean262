import Ecma262.Grammar.JSONScript.Structure
import Ecma262.Grammar.JSONScript.Number

namespace Checks.JSONScriptStructure
open Ecma262 Ecma262.Grammar Ecma262.Grammar.JSONScript Ecma262.Runtime Ecma262.Runtime.JSON

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def sym (n : CodePoint) : Token := ⟨[n],false,[]⟩
def name : Token := ⟨[34,34],false,[]⟩
def minus : Token := ⟨[45],true,[10]⟩

def emptyName (c : Config) : Parse c .StringLiteral [] (input name.text) := by
  refine .call (part := input name.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .chars (ps := [34]) (ts := input [34]) rfl
    (.skip (.chars (ps := [34]) (ts := []) rfl .done))

def field := Parser.Token.literal (lit "\"\"") (.string JSString.empty)
def num := Parser.Token.literal (lit "-0") (.number .negZero)
def atom := Tree.atom (lit "-0") (.number .negZero)
def array := Tree.array [atom,.array []]
def doc := Tree.object [(JSString.empty,array),(JSString.empty,.object [])]
def json : JSONText.Tokens :=
  [.leftBrace,field,.colon,.leftSquare,num,.comma,.leftSquare,.rightSquare,.rightSquare,
    .comma,field,.colon,.leftBrace,.rightBrace,.rightBrace]
def tokens : Grammar.Stream :=
  [sym 123,name,sym 58,sym 91,minus,sym 48,sym 44,sym 91,sym 93,sym 93,sym 44,
    name,sym 58,sym 123,sym 125,sym 125]

theorem shape : JSONText.Expression json doc := by
  have elements : JSONText.Elements [num,.comma,.leftSquare,.rightSquare] [atom,.array []] :=
    .more (xs := [num]) (ys := [.leftSquare,.rightSquare]) (ts := [atom]) (.first .literal) .emptyArray
  have items : JSONText.Expression [.leftSquare,num,.comma,.leftSquare,.rightSquare,.rightSquare]
      array := .array (xs := [num,.comma,.leftSquare,.rightSquare]) elements
  exact .object (xs := json.tail.dropLast)
    (.nextMember (xs := [field,.colon,.leftSquare,num,.comma,.leftSquare,.rightSquare,.rightSquare])
      (ys := [.leftBrace,.rightBrace]) (ps := [(JSString.empty,array)]) (.firstMember items) .emptyObject)

theorem align (c : Config) : Correspond c json tokens := by
  have key : Piece c field [name] := .string rfl rfl ⟨emptyName c⟩
  have minusZero : Piece c num [minus,sym 48] :=
    .negative rfl rfl rfl (number_token_config c [48] (.zero (.whole .absent)) [44]
      ⟨44,[],rfl,by decide⟩).1
  exact .cons (.leftBrace (t := sym 123) rfl) (.cons key
    (.cons (.colon (t := sym 58) rfl) (.cons (.leftSquare (t := sym 91) rfl)
    (.cons minusZero (.cons (.comma (t := sym 44) rfl) (.cons (.leftSquare (t := sym 91) rfl)
    (.cons (.rightSquare (t := sym 93) rfl) (.cons (.rightSquare (t := sym 93) rfl)
    (.cons (.comma (t := sym 44) rfl) (.cons key (.cons (.colon (t := sym 58) rfl)
    (.cons (.leftBrace (t := sym 123) rfl) (.cons (.rightBrace (t := sym 125) rfl)
    (.cons (.rightBrace (t := sym 125) rfl) .nil))))))))))))))

theorem nested (c : Config) (env : Env) :
    Nonempty (Parse c .Script [] (sym 40 :: (tokens ++ [sym 41,sym 59]))) ∧
    Nonempty (Parse c .ParenthesizedExpression (arrowArgs env) (sym 40 :: (tokens ++ [sym 41]))) :=
  ⟨wrapped shape (align c) rfl rfl rfl,supplemental shape (align c) rfl rfl env⟩

theorem authentic (choice : NumericText.Choice) :
    let text := lit "{\"\":[\n-0,[]],\"\":{}}"
    Parser.document choice text = some doc ∧
    rawTokens (sym 40 :: (tokens ++ [sym 41,sym 59])) = Script.wrapped text := ⟨rfl,rfl⟩

theorem separated_minus (c : Config) :
    ¬Piece c num [minus,{sym 48 with leading := [32]}] := by
  intro p
  cases p
  contradiction

end Checks.JSONScriptStructure
