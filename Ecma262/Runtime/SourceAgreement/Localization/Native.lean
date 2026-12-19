module

public import Ecma262.Runtime.SourceAgreement.Localization.Cover

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Native
open Grammar LexicalAudit

private def tok (ps : Source) : Token := ⟨ps,false,[]⟩
private def function := tok [102,117,110,99,116,105,111,110]
private def getter := tok [103,101,116]
private def tail := [tok [40],tok [41],tok [123],tok [91],
  tok [110,97,116,105,118,101],tok [99,111,100,101],tok [93],tok [125]]

/-- The words of the implementation-defined representation
`function get() { [native code] }` in Function.prototype.toString. -/
def words := function :: getter :: tail

private def name (c : Config) :
    Derivation c (productions c) (fun _ => false) [.call .IdentifierName []]
      (input getter.text) [] :=
  .call (part := input [103,101,116]) (ts := []) (.tail _ (.head _)) (by simp)
    (.call (part := input [103,101]) (ts := input [116]) (.tail _ (.head _)) (by simp)
      (.call (part := input [103]) (ts := input [101,116]) (.head _) (by simp)
        (.call (part := input [103]) (ts := input [101,116]) (.head _) (by simp)
          (.call (part := input [103]) (ts := input [101,116]) (.head _) (by simp)
            (.call (part := input [103]) (ts := input [101,116]) (.head _) (by simp)
              (.char (p := 103) rfl .done) rfl .done) rfl .done) rfl .done) rfl
        (.call (part := input [101]) (ts := input [116]) (.head _) (by simp)
          (.call (part := input [101]) (ts := input [116]) (.head _) (by simp)
            (.call (part := input [101]) (ts := input [116]) (.head _) (by simp)
              (.char (p := 101) rfl .done) rfl .done) rfl .done) rfl .done)) rfl
      (.call (part := input [116]) (ts := []) (.head _) (by simp)
        (.call (part := input [116]) (ts := []) (.head _) (by simp)
          (.call (part := input [116]) (ts := []) (.head _) (by simp)
            (.char (p := 116) rfl .done) rfl .done) rfl .done) rfl .done)) rfl .done

private def finish (c : Config) :
    Derivation c (productions c) (fun _ => false)
      [.word [40],.call .FormalParameters [.off .Yield,.off .Await],.word [41],.word [123],
       .word [91],.word [110,97,116,105,118,101],.word [99,111,100,101],.word [93],.word [125]]
      tail [] :=
  .word rfl (.call (part := []) (ts := tail.tail) (.head _) (by simp) .done rfl
    (.word rfl (.word rfl (.word rfl (.word rfl (.word rfl (.word rfl (.word rfl .done))))))))

def accessor (c : Config) : Parse c .NativeFunction [] words :=
  .call (part := words) (ts := []) (.head _) (by simp)
    (.word rfl (.take (.call (part := [getter]) (ts := tail) (.head _) (by simp)
      (.word rfl .done) rfl (.skip (finish c))))) rfl .done

def property (c : Config) : Parse c .NativeFunction [] words :=
  .call (part := words) (ts := []) (.head _) (by simp)
    (.word rfl (.skip (.take (.call (part := [getter]) (ts := tail) (.head _) (by simp)
      (.call (part := [getter]) (ts := tail) (.head _) (by simp)
        (.token (name c) .done) rfl .done) rfl (finish c))))) rfl .done

/-- Optional accessor and optional property name lead to genuinely
distinct derivation trees. This is a different goal from Script or Module. -/
theorem ambiguous (c : Config) : Fork c .NativeFunction [] words := by
  refine ⟨accessor c,property c,?_⟩
  intro same
  have symbol := congrArg (fun x => x.children[1]?.bind Node.symbol) same
  change some NT.NativeFunctionAccessor = some NT.PropertyName at symbol
  contradiction

end Ecma262.Runtime.SourceAgreement.Localization.Native
