import Ecma262.Runtime.JSONParse
import Ecma262.Runtime.Laws

namespace Checks.JSONParse
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JSON
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem parses_negative_zero (r : Realm) :
    JSON.parse r (.string (lit " \n-0.00e+4\t")) .undefined = .done (.number .negZero) := by rfl

theorem preserves_escapes (choice : NumericText.Choice) :
    Parser.document choice (lit "\"a\\uD800\\n\\\"\\\\\"") =
      some (.atom (lit "\"a\\uD800\\n\\\"\\\\\"") (.string ⟨[97,0xD800,10,34,92],by decide⟩)) := by rfl

theorem nested (choice : NumericText.Choice) :
    Parser.document choice (lit "{\"x\": [true, null, {}], \"x\": []}") =
      some (.object [(lit "x", .array [.atom (lit "true") (.boolean true),
         .atom (lit "null") .null,.object []]),(lit "x",.array [])]) := by rfl

theorem rejects_trailing_comma (r : Realm) :
    JSON.parse r (.string (lit "[null,]")) .undefined = .raise .syntaxError := by rfl

theorem rejects_literal_control (r : Realm) :
    JSON.parse r (.string (lit "\"a\nb\"")) .undefined = .raise .syntaxError := by rfl

theorem rejects_leading_zero (r : Realm) :
    JSON.parse r (.string (lit "01")) .undefined = .raise .syntaxError := by rfl

theorem rejects_comment (r : Realm) :
    JSON.parse r (.string (lit "/*x*/42")) .undefined = .raise .syntaxError := by rfl

theorem duplicate_last {α : Type u} (k : JSString) (a b : α) :
    lastDefinition [(k,a),(k,b)] k = some b := by simp [lastDefinition]

theorem negative_zero_changed (t : Tree) (k : JSString) :
    Revive.corresponding (some ⟨t,k,.number .negZero,[],[]⟩) (.number .zero) = none := by rfl

theorem unmodified (p : ParseRecord) : Revive.corresponding (some p) p.value = some p := by
  simp [Revive.corresponding,Value.sameValue]

theorem ignored_failed_deletion (h : Heap) (δ : Dispatch) (o : ObjectId) (k : JSString)
    (failure : Executes δ h (.invoke o (.delete (.str k))) h' (.ok false)) :
    Runs δ h (Revive.applyResult o k .undefined) h' (.ok ()) :=
  .step failure .done

theorem ignored_failed_definition (h : Heap) (δ : Dispatch) (o : ObjectId) (k : JSString)
    (v : Value) (present : v ≠ .undefined)
    (failure : Executes δ h (.invoke o (.defineOwn (.str k) (dataDescriptor v))) h' (.ok false)) :
    Runs δ h (Revive.applyResult o k v) h' (.ok ()) := by
  simp only [Revive.applyResult,present,↓reduceIte]
  exact .step failure .done

theorem proto_data (r : Realm) (h : Heap) (obj : ObjectId) (fresh : h.objects obj = none) :
    let protoKey := key "__proto__"
    let base := Ordinary.create (some r.objectProto)
    let first := base.put protoKey ⟨.data .null true,true,true⟩
    let last := first.put protoKey ⟨.data (.boolean true) true,true,true⟩
    let h₁ := h.set obj {base}
    let h₂ := h₁.set obj {base := first}
    Runs (objectDispatch r) h
      (JSON.parse r (.string (lit "{\"__proto__\":null,\"__proto__\":true}")) .undefined)
      (h₂.set obj {base := last}) (.ok (.object obj)) := by
  intro protoKey base first last h₁ h₂
  have live : h₁.objects obj = some {base} := Heap.get_set _ _ _
  have second : h₂.objects obj = some {base := first} := Heap.get_set _ _ _
  refine .step (.alloc fresh) ?_
  refine .step (.invoke live (body := saveChange obj {base} (true,first)) rfl
    (.step (.write live) .done)) ?_
  exact .step (.invoke second (body := saveChange obj {base := first} (true,last)) rfl
    (.step (.write second) .done)) .done

theorem primitive_source (r : Realm) (h : Heap) (holder ctx : ObjectId)
    (k src : JSString) (v : Value) (primitive : v.kind ≠ .object)
    (cell : Cell) (found : h.objects holder = some cell) (ordinary : cell.flavor = .ordinary)
    (data : cell.base.own (.str k) = some ⟨.data v w,e,f⟩)
    (fresh : h.objects ctx = none) :
    let snap : ParseRecord := ⟨.atom src v,k,v,[],[]⟩
    let base := Ordinary.create (some r.objectProto)
    let filled := base.put (key "source") ⟨.data (.string src) true,true,true⟩
    let allocated := h.set ctx {base}
    Runs (objectDispatch r) h (Revive.visit r holder k (some snap))
      (allocated.set ctx {base := filled}) (.ok (.walk ⟨holder,k,v,ctx⟩ .leaf)) := by
  intro snap base filled allocated
  have live : allocated.objects ctx = some {base} := Heap.get_set _ _ _
  unfold Revive.visit
  apply Runs.bind_normal (ordinary_data_get r holder _ cell found ordinary data (.object holder))
  refine .step (.alloc fresh) ?_
  have unchanged : Revive.corresponding (some snap) v = some snap := unmodified snap
  simp only [Program.bind, unchanged]
  cases v <;> try contradiction
  all_goals
    exact .step (.invoke live (body := saveChange ctx {base} (true,filled)) rfl
      (.step (.write live) .done)) .done

theorem reviver_receives_source_context (r : Realm) (δ : Dispatch) (f : ObjectId)
    (caller : Revive.Caller) (tail : List Revive.Continuation)
    (proceed : Runs δ h (call (.object f) (.object caller.holder)
      [.string caller.name,caller.value,.object caller.context]) h' (.ok v)) :
    Runs δ h (Revive.transition r f (.walk caller .leaf,tail))
      h' (.ok (.inl (.deliver v,tail))) := by
  apply Runs.bind_normal proceed
  exact .done

theorem hex_read (u : Unit16) :
    NumericText.readDigits ⟨16,by decide⟩
      [(hexUnit (u.val/4096)).val,(hexUnit (u.val/256)).val,
       (hexUnit (u.val/16)).val,(hexUnit u.val).val] = some u.val := by
  have small : ∀ n : Nat, n % 16 < 16 := fun n => Nat.mod_lt _ (by decide)
  simp [NumericText.readDigits,List.foldlM,Ecma262.Runtime.JSON.hexUnit_digitValue,small,guard]
  omega

theorem decode_escape (u : Unit16) (xs decoded : Units)
    (ok : Parser.decodeStringTail xs = some decoded) :
    Parser.decodeStringTail (unicodeEscape u ++ xs) = some (u :: decoded) := by
  rw [Parser.decodeStringTail.eq_def]
  simp [unicodeEscape,show (92 : Unit16).val = 92 from rfl,
    show (117 : Unit16).val = 117 from rfl,hex_read,u.isLt,ok]

theorem decode_plain (u : Unit16) (bound : 32 ≤ u.val) (q : u.val ≠ 34)
    (b : u.val ≠ 92) (xs decoded : Units) (ok : Parser.decodeStringTail xs = some decoded) :
    Parser.decodeStringTail (u :: xs) = some (u :: decoded) := by
  rw [Parser.decodeStringTail.eq_def]
  simp [q,b,bound,ok,guard]

theorem decode_point (p : CodePoint) (xs decoded : Units)
    (ok : Parser.decodeStringTail xs = some decoded) :
    Parser.decodeStringTail (quotePoint p ++ xs) = some (UTF16.encode p ++ decoded) := by
  unfold quotePoint
  split
  all_goals try
    rename_i eq
    simp only [UTF16.encode,eq]
    change (do let ys ← Parser.decodeStringTail xs; pure (_ :: ys)) = some (_ :: decoded)
    rw [ok]
    rfl
  split
  · rename_i h
    have small : p.val < 65536 := by omega
    rw [UTF16.encode,dite_eq_left small]
    exact decode_escape _ xs decoded ok
  · unfold UTF16.encode
    split
    · exact decode_plain _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) _ _ ok
    · exact decode_plain _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) _ _
        (decode_plain _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) _ _ ok)

theorem quoted_body_roundtrip (s : JSString) :
    Parser.decodeStringTail (quotedUnits s).tail = some s.val := by
  have points (ps : List CodePoint) :
      Parser.decodeStringTail (ps.flatMap quotePoint ++ [34]) = some (ps.flatMap UTF16.encode) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc]
      exact decode_point p _ _ ih
  have result := points (UTF16.stringToCodePoints s)
  simp only [UTF16.stringToCodePoints,List.flatMap_map,UTF16.scan_roundtrip] at result
  simp only [quotedUnits,List.cons_append,List.tail_cons,UTF16.stringToCodePoints,List.flatMap_map]
  exact result

def InString (units : Units) : Prop :=
  ∀ (choice : NumericText.Choice) (rev : Units),
    units.foldlM (Parser.readUnit choice) (Parser.LexState.inside rev false,[]) =
      some (.inside (units.reverse ++ rev) false,[])

theorem InString.append {xs ys : Units} (a : InString xs) (b : InString ys) : InString (xs ++ ys) := by
  intro choice rev
  rw [List.foldlM_append, a]
  simp [b _ _, List.reverse_append]

theorem safe_single (u : Unit16) (a : u.val ≠ 34) (b : u.val ≠ 92) : InString [u] := by
  intro choice rev
  simp [Parser.readUnit,a,b]

theorem safe_hex (n : Nat) : InString [hexUnit n] := by
  apply safe_single <;> unfold hexUnit <;> split <;> dsimp <;> omega

theorem escaped (c : Unit16) : InString [92,c] := by
  intro choice rev
  rfl

theorem quote_point_in_string (p : CodePoint) : InString (quotePoint p) := by
  unfold quotePoint
  split <;> try exact escaped _
  split
  · exact (escaped 117).append ((safe_hex _).append
      ((safe_hex _).append ((safe_hex _).append (safe_hex _))))
  · unfold UTF16.encode
    split
    · exact safe_single _ (by dsimp; omega) (by dsimp; omega)
    · exact (safe_single _ (by dsimp; omega) (by dsimp; omega)).append
        (safe_single _ (by dsimp; omega) (by dsimp; omega))

theorem quoted_core (ps : List CodePoint) : InString (ps.flatMap quotePoint) := by
  induction ps with
  | nil => intro choice rev; rfl
  | cons p rest ih =>
    rw [List.flatMap_cons]
    exact (quote_point_in_string p).append ih

theorem quoted_token (choice : NumericText.Choice) (s : JSString) (h : (quotedUnits s).length < 2^53) :
    Parser.tokenize choice ⟨quotedUnits s,h⟩ =
      some [.literal ⟨quotedUnits s,h⟩ (.string s)] := by
  let body := (UTF16.stringToCodePoints s).flatMap quotePoint
  let spelling := 34 :: body ++ [34]
  have valid : Grammar.fromUnits spelling = some ⟨quotedUnits s,h⟩ := by
    change Grammar.fromUnits (quotedUnits s) = _
    simp [Grammar.fromUnits,h]
  have decoded : Parser.decodeStringTail (body ++ [34]) = some s.val := by
    simpa only [quotedUnits,List.cons_append,List.tail_cons] using quoted_body_roundtrip s
  have value : Grammar.fromUnits s.val = some s := by simp [Grammar.fromUnits,s.property]
  have read : (quotedUnits s).foldlM (Parser.readUnit choice) (Parser.LexState.outside [],[]) =
      some (.outside [],[.literal ⟨quotedUnits s,h⟩ (.string s)]) := by
    change (body ++ [34]).foldlM (Parser.readUnit choice) (Parser.LexState.inside [] false,[]) = _
    rw [List.foldlM_append,quoted_core _ choice []]
    dsimp [spelling, body] at valid decoded
    simp only [List.append_nil,Option.bind_eq_bind,Option.bind_some, List.foldlM_cons,
      List.foldlM_nil,bind_pure]
    simp [Parser.readUnit,show (34 : Unit16).val = 34 from rfl,decoded,value,valid]
  unfold Parser.tokenize
  rw [read]
  rfl

theorem parse_quoted (r : Realm) (s : JSString) (h : (quotedUnits s).length < 2^53) :
    JSON.parse r (.string ⟨quotedUnits s,h⟩) .undefined = .done (.string s) := by
  have parsed : parseJSON r ⟨quotedUnits s,h⟩ =
      .done ⟨.atom ⟨quotedUnits s,h⟩ (.string s),.string s⟩ := by
    unfold parseJSON Parser.document
    rw [quoted_token]
    rfl
  unfold JSON.parse
  change Program.bind (parseJSON r ⟨quotedUnits s,h⟩) _ = _
  rw [parsed]
  rfl

/-- Full stringify/parse round trip through a freshly allocated wrapper,
including lone surrogates. The sole length bound is the String domain. -/
theorem string_roundtrip (r : Realm) (h : Heap) (wrapper : ObjectId)
    (fresh : h.objects wrapper = none) (s : JSString) (fits : (quotedUnits s).length < 2^53) :
    ∃ h' text,
      Runs (objectDispatch r) h (stringify r (.string s) .undefined .undefined) h' (.ok text) ∧
      Runs (objectDispatch r) h' (JSON.parse r text .undefined) h' (.ok (.string s)) := by
  let base := Ordinary.create (some r.objectProto)
  let blank : Cell := {base}
  let wrapped : Cell := {base := base.put (.str JSString.empty) ⟨.data (.string s) true,true,true⟩}
  let before := h.set wrapper blank
  let after := before.set wrapper wrapped
  let text : JSString := ⟨quotedUnits s,fits⟩
  have initial : before.objects wrapper = some blank := Heap.get_set _ _ _
  have filled : after.objects wrapper = some wrapped := Heap.get_set _ _ _
  refine ⟨after,.string text,?_,?_⟩
  · refine .step (.alloc fresh) ?_
    refine .step (.invoke initial (body := saveChange wrapper blank (true,wrapped.base)) rfl
      (.step (.write initial) .done)) ?_
    let next : Machine := (.deliver (some text),[])
    refine .loop (.more (next := next) (h' := after) ?_ (.stop (result := some text) .done)) .done
    refine .step (response := .ok (.string s)) (h' := after) (.invoke filled
      (body := ordinaryGet wrapper (.str JSString.empty) (.object wrapper)) rfl ?_)
      ?_
    · exact .step (.invoke filled (body := .done (wrapped.base.own (.str JSString.empty))) rfl .done) .done
    · refine .step (.string fits) ?_
      exact .done
  · rw [show JSON.parse r (.string text) .undefined = .done (.string s) from parse_quoted r s fits]
    exact .done

namespace WrappedNull
open Grammar

def lp : Grammar.Token := ⟨[40],false,[]⟩
def rp : Grammar.Token := ⟨[41],false,[]⟩
def tokenNull : Grammar.Token := ⟨[110,117,108,108],false,[]⟩
def semi : Grammar.Token := ⟨[59],false,[]⟩
def tokens := [lp,tokenNull,rp,semi]

macro "jsonHead" span:term "leaves" tail:term : tactic =>
  `(tactic| refine Derivation.call (part := $span) (ts := $tail) (r := ⟨[],_,.always⟩)
      (List.Mem.head _) (by simp) ?_ rfl .done)

def inside (ρ : Env) :
    Derivation {} (productions {}) ρ
      [.call .AssignmentExpression [.pass .In,.pass .Yield,.pass .Await]]
      [tokenNull,rp,semi] [rp,semi] := by
  iterate 19 jsonHead [tokenNull] leaves [rp,semi]
  refine Derivation.call (part := [tokenNull]) (ts := [rp,semi])
    (r := ⟨[],[.call .Literal []],.always⟩) (.tail _ (.tail _ (.head _)))
    (by simp) ?_ rfl .done
  jsonHead [tokenNull] leaves [rp,semi]
  refine .token (t := tokenNull) ?_ .done
  jsonHead (input tokenNull.text) leaves []
  exact .chars (ps := tokenNull.text) (ts := []) rfl .done

def parenthesized (ρ : Env) :
    Derivation {} (productions {}) ρ
      [.call .AssignmentExpression [.pass .In,.pass .Yield,.pass .Await]]
      tokens [semi] := by
  iterate 19 jsonHead [lp,tokenNull,rp] leaves [semi]
  refine Derivation.call (part := [lp,tokenNull,rp]) (ts := [semi])
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lp,tokenNull,rp]) (ts := [semi])
    (r := ⟨[],[.word [40],.call .Expression [.on .In,.pass .Yield,.pass .Await],
      .opt (.word [44]),.word [41]],.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := lp) rfl ?_) rfl .done
  refine Derivation.call (part := [tokenNull]) (ts := [rp,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (inside _) rfl (.skip (.word (t := rp) rfl .done))

def script : Parse {} .Script [] tokens := by
  jsonHead tokens leaves []
  refine .take ?_
  iterate 3 jsonHead tokens leaves []
  refine Derivation.call (part := tokens) (ts := [])
    (r := ⟨[],[.call .ExpressionStatement [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  jsonHead tokens leaves []
  refine .look rfl ?_
  refine Derivation.call (part := [lp,tokenNull,rp]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (parenthesized _) rfl (.word (t := semi) rfl .done)

theorem source : rawTokens tokens = JSON.Script.wrapped (lit "null") := rfl

theorem agrees (choice : NumericText.Choice) :
    JSON.Script.project choice (root script) = Parser.document choice (lit "null") := by rfl

end WrappedNull
end Checks.JSONParse
