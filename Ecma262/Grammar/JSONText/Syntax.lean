module

public import Ecma262.Grammar.JSONText.Lexical

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.JSONText
open Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSON.Parser

/-- ECMA-404 §§3–5. The lexical classes distinguish strings because
only they can be object names. No implementation limit, ECMAScript value
or rounding choice appears in a derivation of Document. -/
inductive Kind where
  | atom | string
  | leftSquare | rightSquare | leftBrace | rightBrace | colon | comma

def tag : Parser.Token → Kind
  | .literal _ (.string _) => .string
  | .literal _ _ => .atom
  | .leftSquare => .leftSquare
  | .rightSquare => .rightSquare
  | .leftBrace => .leftBrace
  | .rightBrace => .rightBrace
  | .colon => .colon
  | .comma => .comma

inductive Word : Units → Prop where
  | null : Word [110,117,108,108]
  | trueWord : Word [116,114,117,101]
  | falseWord : Word [102,97,108,115,101]
  | number (form : NumberSyntax (us.map Fin.val)) : Word us

inductive Lexical : Units → List Kind → Prop where
  | nil : Lexical [] []
  | whitespace (space : White u) (rest : Lexical xs ts) :
      Lexical (u :: xs) ts
  | punctuation (mark : Structural u tok) (rest : Lexical xs ts) :
      Lexical (u :: xs) (tag tok :: ts)
  | string (body : Body tail decoded) (rest : Lexical xs ts) :
      Lexical (34 :: tail ++ xs) (.string :: ts)
  | bare (word : Word us) (sep : Delimited xs) (rest : Lexical xs ts) :
      Lexical (us ++ xs) (.atom :: ts)

/- ECMA-404 §§5–7. Syntactic values, nonempty arrays of values and
nonempty lists of object members, before any semantic interpretation. -/
mutual
inductive JsonValue : List Kind → Prop where
  | atom : JsonValue [.atom]
  | string : JsonValue [.string]
  | emptyArray : JsonValue [.leftSquare,.rightSquare]
  | emptyObject : JsonValue [.leftBrace,.rightBrace]
  | array (items : ArrayItems xs) : JsonValue (.leftSquare :: xs ++ [.rightSquare])
  | object (items : ObjectItems xs) : JsonValue (.leftBrace :: xs ++ [.rightBrace])
inductive ArrayItems : List Kind → Prop where
  | first (item : JsonValue xs) : ArrayItems xs
  | more (prior : ArrayItems xs) (item : JsonValue ys) : ArrayItems (xs ++ .comma :: ys)
inductive ObjectItems : List Kind → Prop where
  | firstMember (item : JsonValue xs) : ObjectItems (.string :: .colon :: xs)
  | nextMember (prior : ObjectItems xs) (item : JsonValue ys) :
      ObjectItems (xs ++ .comma :: .string :: .colon :: ys)
end

def Document (us : Units) : Prop := ∃ ks, Lexical us ks ∧ JsonValue ks

/-- The representation of the input code points by UTF-16 code units
is lossless for syntax. Every non-BMP point is permitted unescaped
in a string and neither member of its encoding is an ASCII delimiter. -/
def Text (points : List CodePoint) : Prop := Document (points.flatMap UTF16.encode)

theorem plain_codepoint (p : CodePoint) (allowed : 32 ≤ p.val ∧ p.val ≠ 34 ∧ p.val ≠ 92)
    (b : Body xs ys) : Body (UTF16.encode p ++ xs) (UTF16.encode p ++ ys) := by
  unfold UTF16.encode
  split
  · exact .plain allowed b
  · exact .plain (by dsimp; omega) (.plain (by dsimp; omega) b)

theorem Bare.word (form : Bare choice s v) :
    Word s.val ∧ tag (.literal s v) = .atom := by
  cases form with
  | null => exact ⟨.null,rfl⟩
  | trueWord => exact ⟨.trueWord,rfl⟩
  | falseWord => exact ⟨.falseWord,rfl⟩
  | number num _ => exact ⟨.number num,rfl⟩

theorem Word.elaborate (choice : NumericText.Choice) (word : Word us)
    (bound : us.length < 2^53) :
    ∃ s v, us = s.val ∧ Bare choice s v := by
  cases word with
  | null => exact ⟨_,_,rfl,.null⟩
  | trueWord => exact ⟨_,_,rfl,.trueWord⟩
  | falseWord => exact ⟨_,_,rfl,.falseWord⟩
  | number form =>
    obtain ⟨n,result⟩ := form.decimal choice
    exact ⟨⟨_,bound⟩,.number n,rfl,.number form result⟩

theorem Scan.lexical (scan : Scan choice us ts) : Lexical us (ts.map tag) := by
  induction scan with
  | nil => exact .nil
  | whitespace space _ ih => exact .whitespace space ih
  | punctuation mark _ ih => exact .punctuation mark ih
  | string body _ _ ih => exact .string body ih
  | bare form sep _ ih =>
    rw [List.map_cons,form.word.2]
    exact .bare form.word.1 sep ih

theorem Lexical.elaborate (choice : NumericText.Choice) (lex : Lexical us ks)
    (bound : us.length < 2^53) :
    ∃ ts, ts.map tag = ks ∧ Scan choice us ts := by
  induction lex with
  | nil => exact ⟨[],rfl,.nil⟩
  | whitespace space _ ih =>
    obtain ⟨ts,rfl,scan⟩ := ih (by simp at bound; omega)
    exact ⟨_,rfl,.whitespace space scan⟩
  | @punctuation _ tok _ _ mark _ ih =>
    obtain ⟨ts,rfl,scan⟩ := ih (by simp at bound; omega)
    exact ⟨tok :: ts,rfl,.punctuation mark scan⟩
  | @string tail decoded _ _ body _ ih =>
    simp at bound
    obtain ⟨ts,rfl,scan⟩ := ih (by omega)
    have limit := body.bound
    let s : JSString := ⟨decoded,by omega⟩
    let spelling : JSString := ⟨34::tail,by simp; omega⟩
    exact ⟨.literal spelling (.string s) :: ts,rfl,.string body rfl scan⟩
  | bare word sep _ ih =>
    simp only [List.length_append] at bound
    obtain ⟨ts,rfl,scan⟩ := ih (by omega)
    obtain ⟨s,v,rfl,form⟩ := word.elaborate choice (by omega)
    exact ⟨.literal s v :: ts,by rw [List.map_cons,form.word.2],.bare form sep scan⟩

theorem Expression.tags (expr : Expression ts t) : JsonValue (ts.map tag) := by
  induction expr using Expression.rec
      (motive_2 := fun xs _ _ => ArrayItems (xs.map tag))
      (motive_3 := fun xs _ _ => ObjectItems (xs.map tag)) with
  | @literal s v => cases v <;> first | exact .atom | exact .string
  | emptyArray => exact .emptyArray
  | emptyObject => exact .emptyObject
  | array _ ih => simpa [tag] using JsonValue.array ih
  | object _ ih => simpa [tag] using JsonValue.object ih
  | first _ ih => exact .first ih
  | more _ _ left right => simpa [tag] using ArrayItems.more left right
  | firstMember _ ih => exact .firstMember ih
  | nextMember _ _ left right => simpa [tag] using ObjectItems.nextMember left right

theorem atom_inv {t : Parser.Token} (h : tag t = .atom) :
    ∃ s v, t = .literal s v := by
  cases t <;> first | contradiction | exact ⟨_,_,rfl⟩

theorem string_inv {t : Parser.Token} (h : tag t = .string) :
    ∃ s k, t = .literal s (.string k) := by
  cases t with
  | literal s v => cases v <;> first | contradiction | exact ⟨_,_,rfl⟩
  | _ => contradiction

private theorem leftSquare {t : Parser.Token} (h : tag t = .leftSquare) :
    t = .leftSquare := by cases t <;> simp_all [tag] <;> split at h <;> contradiction
private theorem rightSquare {t : Parser.Token} (h : tag t = .rightSquare) :
    t = .rightSquare := by cases t <;> simp_all [tag] <;> split at h <;> contradiction
private theorem leftBrace {t : Parser.Token} (h : tag t = .leftBrace) :
    t = .leftBrace := by cases t <;> simp_all [tag] <;> split at h <;> contradiction
private theorem rightBrace {t : Parser.Token} (h : tag t = .rightBrace) :
    t = .rightBrace := by cases t <;> simp_all [tag] <;> split at h <;> contradiction
private theorem colon {t : Parser.Token} (h : tag t = .colon) :
    t = .colon := by cases t <;> simp_all [tag] <;> split at h <;> contradiction
private theorem comma {t : Parser.Token} (h : tag t = .comma) :
    t = .comma := by cases t <;> simp_all [tag] <;> split at h <;> contradiction

theorem JsonValue.elaborate (value : JsonValue ks) (tags : ts.map tag = ks) :
    ∃ t, Expression ts t := by
  induction value using JsonValue.rec
      (motive_2 := fun ks _ => ∀ ts, ts.map tag = ks → ∃ items, Elements ts items)
      (motive_3 := fun ks _ => ∀ ts, ts.map tag = ks → ∃ items, Members ts items)
      generalizing ts with
  | atom =>
    obtain ⟨_,rfl,h⟩ := List.map_eq_singleton_iff.mp tags
    obtain ⟨_,_,rfl⟩ := atom_inv h
    exact ⟨_,.literal⟩
  | string =>
    obtain ⟨_,rfl,h⟩ := List.map_eq_singleton_iff.mp tags
    obtain ⟨_,_,rfl⟩ := string_inv h
    exact ⟨_,.literal⟩
  | emptyArray =>
    obtain ⟨_,_,rfl,l,remaining⟩ := List.map_eq_cons_iff.mp tags
    obtain ⟨_,rfl,r⟩ := List.map_eq_singleton_iff.mp remaining
    rw [leftSquare l,rightSquare r]
    exact ⟨_,.emptyArray⟩
  | emptyObject =>
    obtain ⟨_,_,rfl,l,remaining⟩ := List.map_eq_cons_iff.mp tags
    obtain ⟨_,rfl,r⟩ := List.map_eq_singleton_iff.mp remaining
    rw [leftBrace l,rightBrace r]
    exact ⟨_,.emptyObject⟩
  | array _ ih =>
    obtain ⟨_,_,rfl,head,last⟩ := List.map_eq_append_iff.mp tags
    obtain ⟨_,_,rfl,l,body⟩ := List.map_eq_cons_iff.mp head
    obtain ⟨_,rfl,r⟩ := List.map_eq_singleton_iff.mp last
    rw [leftSquare l,rightSquare r]
    obtain ⟨_,items⟩ := ih _ body
    exact ⟨_,.array items⟩
  | object _ ih =>
    obtain ⟨_,_,rfl,head,last⟩ := List.map_eq_append_iff.mp tags
    obtain ⟨_,_,rfl,l,body⟩ := List.map_eq_cons_iff.mp head
    obtain ⟨_,rfl,r⟩ := List.map_eq_singleton_iff.mp last
    rw [leftBrace l,rightBrace r]
    obtain ⟨_,items⟩ := ih _ body
    exact ⟨_,.object items⟩
  | first _ ih =>
    rename_i ts tags
    obtain ⟨_,item⟩ := ih tags
    exact ⟨_,.first item⟩
  | more _ _ prior ih =>
    rename_i ts tags
    obtain ⟨_,_,rfl,head,rest⟩ := List.map_eq_append_iff.mp tags
    obtain ⟨_,_,rfl,c,tail⟩ := List.map_eq_cons_iff.mp rest
    obtain ⟨_,items⟩ := prior _ head
    obtain ⟨_,item⟩ := ih tail
    rw [comma c]
    exact ⟨_,.more items item⟩
  | firstMember _ ih =>
    rename_i ts tags
    obtain ⟨_,_,rfl,s,rest⟩ := List.map_eq_cons_iff.mp tags
    obtain ⟨_,_,rfl,c,tail⟩ := List.map_eq_cons_iff.mp rest
    obtain ⟨_,_,rfl⟩ := string_inv s
    obtain ⟨_,item⟩ := ih tail
    rw [colon c]
    exact ⟨_,.firstMember item⟩
  | nextMember _ _ prior ih =>
    rename_i ts tags
    obtain ⟨_,_,rfl,head,rest⟩ := List.map_eq_append_iff.mp tags
    obtain ⟨_,_,rfl,d,key⟩ := List.map_eq_cons_iff.mp rest
    obtain ⟨_,_,rfl,s,member⟩ := List.map_eq_cons_iff.mp key
    obtain ⟨_,_,rfl,c,tail⟩ := List.map_eq_cons_iff.mp member
    obtain ⟨_,_,rfl⟩ := string_inv s
    obtain ⟨_,items⟩ := prior _ head
    obtain ⟨_,item⟩ := ih tail
    rw [comma d,colon c]
    exact ⟨_,.nextMember items item⟩

end Ecma262.Grammar.JSONText
