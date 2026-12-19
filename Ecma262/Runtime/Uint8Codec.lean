module

public import Ecma262.Runtime.URI

@[expose] public section

namespace Ecma262.Runtime.Uint8
open Memory

abbrev Octet := Fin 256
abbrev Sextet := Fin 64

inductive Alphabet where
  | standard | url
  deriving DecidableEq, Repr

inductive LastChunkHandling where
  | loose | strict | stopBeforePartial
  deriving DecidableEq, Repr

/-- A syntax failure leaves all earlier complete chunks available.
The runtime materializes the fresh SyntaxError before copying these bytes. -/
structure DecodeResult where
  read : Nat
  bytes : Bytes
  syntaxError : Bool := false
  deriving DecidableEq, Repr

def asciiWhitespace (u : Unit16) : Bool := [9,10,12,13,32].contains u

def skipAsciiWhitespace (xs : Units) : Units := xs.dropWhile asciiWhitespace

/-- RFC 4648 §§4–5. The alphabets differ on exactly two sextets. -/
def encodeDigit (alphabet : Alphabet) (d : Sextet) : Unit16 :=
  if h : d.val < 26 then ⟨65 + d.val,by omega⟩
  else if h : d.val < 52 then ⟨97 + (d.val - 26),by omega⟩
  else if h : d.val < 62 then ⟨48 + (d.val - 52),by omega⟩
  else if d.val = 62 then (if alphabet == .standard then 43 else 45)
  else (if alphabet == .standard then 47 else 95)

def decodeDigit (alphabet : Alphabet) (u : Unit16) : Option Sextet :=
  if h : 65 ≤ u.val ∧ u.val ≤ 90 then some ⟨u.val - 65, by omega⟩
  else if h : 97 ≤ u.val ∧ u.val ≤ 122 then some ⟨26 + (u.val - 97), by omega⟩
  else if h : 48 ≤ u.val ∧ u.val ≤ 57 then some ⟨52 + (u.val - 48), by omega⟩
  else if u = (if alphabet == .standard then 43 else 45) then some 62
  else if u = (if alphabet == .standard then 47 else 95) then some 63
  else none

structure Chunk where
  a : Sextet
  b : Sextet
  c : Sextet
  d : Sextet
  deriving DecidableEq, Repr

def encodeChunk (x y z : Octet) : Chunk :=
  ⟨⟨x.val / 4, by omega⟩,
   ⟨x.val % 4 * 16 + y.val / 16, by omega⟩,
   ⟨y.val % 16 * 4 + z.val / 64, by omega⟩,
   ⟨z.val % 64, by omega⟩⟩

def decodeFullLengthBase64Chunk (q : Chunk) : Octet × Octet × Octet :=
  (⟨q.a.val * 4 + q.b.val / 16, by omega⟩,
   ⟨q.b.val % 16 * 16 + q.c.val / 4, by omega⟩,
   ⟨q.c.val % 4 * 64 + q.d.val, by omega⟩)

def toBase64 (alphabet : Alphabet) (omitPadding : Bool) : Bytes → Units
  | [] => []
  | [x] =>
    let q := encodeChunk x 0 0
    [encodeDigit alphabet q.a,encodeDigit alphabet q.b] ++ if omitPadding then [] else [61,61]
  | [x,y] =>
    let q := encodeChunk x y 0
    [encodeDigit alphabet q.a,encodeDigit alphabet q.b,encodeDigit alphabet q.c] ++
      if omitPadding then [] else [61]
  | x :: y :: z :: rest =>
    let q := encodeChunk x y z
    encodeDigit alphabet q.a :: encodeDigit alphabet q.b :: encodeDigit alphabet q.c ::
      encodeDigit alphabet q.d :: toBase64 alphabet omitPadding rest

inductive FinalChunk where
  | two (a b : Sextet)
  | three (a b c : Sextet)

def decodeFinalBase64Chunk (chunk : FinalChunk) (strict : Bool) : Option Bytes := do
  match chunk with
  | .two a b =>
    let (x,y,_) := decodeFullLengthBase64Chunk ⟨a,b,0,0⟩
    if strict && y != 0 then none else some [x]
  | .three a b c =>
    let (x,y,z) := decodeFullLengthBase64Chunk ⟨a,b,c,0⟩
    if strict && z != 0 then none else some [x,y]

inductive Pending where
  | empty
  | one (a : Sextet)
  | more (chunk : FinalChunk)

structure Scan where
  read : Nat := 0
  bytesRev : Bytes := []
  pending : Pending := .empty

def Scan.stop (state : Scan) (error : Bool := false) : DecodeResult :=
  ⟨state.read,state.bytesRev.reverse,error⟩

def Scan.finish (state : Scan) (len : Nat) (chunk : FinalChunk) (strict : Bool) : DecodeResult :=
  match decodeFinalBase64Chunk chunk strict with
  | some result => ⟨len,state.bytesRev.reverse ++ result,false⟩
  | none => state.stop true

def Scan.atEnd (state : Scan) (len : Nat) (handling : LastChunkHandling) : DecodeResult :=
  match state.pending,handling with
  | .empty,_ => ⟨len,state.bytesRev.reverse,false⟩
  | _,.stopBeforePartial => state.stop
  | .more chunk,.loose => state.finish len chunk false
  | _,_ => state.stop true

def Scan.padding (state : Scan) (len : Nat) (handling : LastChunkHandling) (tail : Units) :
    DecodeResult :=
  let suffix := skipAsciiWhitespace tail
  match state.pending with
  | .more (.two a b) =>
    match suffix with
    | [] => state.stop (handling != .stopBeforePartial)
    | u :: rest =>
      if u == 61 && (skipAsciiWhitespace rest).isEmpty then
        state.finish len (.two a b) (handling == .strict)
      else state.stop true
  | .more (.three a b c) =>
    if suffix.isEmpty then state.finish len (.three a b c) (handling == .strict)
    else state.stop true
  | _ => state.stop true

/-- Reading a digit precedes the remaining-capacity check. Reaching that
limit mid-quantum leaves the entire quantum unread. -/
def scanBase64 (alphabet : Alphabet) (handling : LastChunkHandling) (length : Nat)
    (remaining index : Nat) (state : Scan) (xs : Units) : DecodeResult :=
  if remaining = 0 then state.stop
  else match xs with
  | [] => state.atEnd length handling
  | u :: tail =>
    if asciiWhitespace u then scanBase64 alphabet handling length remaining (index+1) state tail
    else if u = 61 then state.padding length handling tail
    else match decodeDigit alphabet u with
    | none => state.stop true
    | some digit =>
      match state.pending with
      | .empty =>
        scanBase64 alphabet handling length remaining (index+1) {state with pending := .one digit} tail
      | .one a =>
        scanBase64 alphabet handling length remaining (index+1)
          {state with pending := .more (.two a digit)} tail
      | .more (.two a b) =>
        if remaining = 1 then state.stop
        else scanBase64 alphabet handling length remaining (index+1)
          {state with pending := .more (.three a b digit)} tail
      | .more (.three a b c) =>
        if remaining = 2 then state.stop
        else
          let (x,y,z) := decodeFullLengthBase64Chunk ⟨a,b,c,digit⟩
          scanBase64 alphabet handling length (remaining-3) (index+1)
            {read := index+1, bytesRev := z :: y :: x :: state.bytesRev} tail
termination_by structural xs

def fromBase64 (s : JSString) (alphabet : Alphabet) (handling : LastChunkHandling)
    (maxLength : Nat := 2^53-1) : DecodeResult :=
  scanBase64 alphabet handling s.val.length maxLength 0 {} s.val

def hexDigits (x : Octet) : Units :=
  [digit ⟨x.val / 16,by omega⟩,digit ⟨x.val % 16,by omega⟩]

def toHex (bytes : Bytes) : Units := bytes.flatMap hexDigits

def scanHex (remaining index : Nat) (rev : Bytes) (xs : Units) : DecodeResult :=
  if remaining = 0 then ⟨index,rev.reverse,false⟩
  else match xs with
  | [] => ⟨index,rev.reverse,false⟩
  | [_] => ⟨index,rev.reverse,true⟩
  | a :: b :: tail =>
    match URI.hexPair a b with
    | none => ⟨index,rev.reverse,true⟩
    | some byte => scanHex (remaining-1) (index+2) (byte :: rev) tail
termination_by structural xs

def fromHex (s : JSString) (maxLength : Nat := 2^53-1) : DecodeResult :=
  if s.val.length % 2 ≠ 0 then ⟨0,[],true⟩
  else scanHex maxLength 0 [] s.val

end Ecma262.Runtime.Uint8
