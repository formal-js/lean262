module

public import Ecma262.Grammar.JSONText.Lexical

@[expose] public section

namespace Ecma262.Grammar.JSONText.Scanner
open Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSON.Parser
open NumericText

def finish (choice : Choice) : Lexing → Option Tokens
  | (.inside ..,_) => none
  | (.outside pending,out) => (flush choice pending out).map List.reverse

def run (choice : Choice) (st : Lexing) (xs : Units) : Option Tokens :=
  (xs.foldlM (readUnit choice) st).bind (finish choice)

theorem run_cons (choice : Choice) (st : Lexing) (u : Unit16) (xs : Units) :
    run choice st (u :: xs) =
      (readUnit choice st u).bind (fun next => run choice next xs) := by
  simp [run,Option.bind_assoc]

theorem run_nil (choice : Choice) (st : Lexing) : run choice st [] = finish choice st := rfl

theorem run_tokenize (choice : Choice) (s : JSString) :
    tokenize choice s = run choice (.outside [],[]) s.val := by
  unfold tokenize run
  cases s.val.foldlM (readUnit choice) (.outside [],[]) with
  | none => rfl
  | some lex =>
    obtain ⟨state,out⟩ := lex
    cases state with
    | inside => rfl
    | outside pending =>
      simp [finish]
      cases flush choice pending out <;> rfl

theorem mark (h : Structural u tok) (choice : Choice) (pending : Units) (out : Tokens) :
    readUnit choice (.outside pending,out) u =
      (flush choice pending out).map (fun more => (.outside [],tok :: more)) := by
  cases h <;> cases eq : flush choice pending out <;>
    simp [readUnit,show (91 : Unit16).val = 91 from rfl,
      show (93 : Unit16).val = 93 from rfl,show (123 : Unit16).val = 123 from rfl,
      show (125 : Unit16).val = 125 from rfl,show (58 : Unit16).val = 58 from rfl,
      show (44 : Unit16).val = 44 from rfl,punctuation,eq]

theorem white (h : White u) (choice : Choice) (pending : Units) (out : Tokens) :
    readUnit choice (.outside pending,out) u =
      (flush choice pending out).map (fun more => (.outside [],more)) := by
  have ok : [9,10,13,32].contains u.val = true := List.contains_iff_mem.mpr h
  have neq : (u.val == 34) = false := by simp [White] at h; simp; omega
  simp only [readUnit,neq,ok,Bool.false_eq_true,↓reduceIte]
  cases flush choice pending out <;> rfl

theorem quote (choice : Choice) (pending : Units) (out : Tokens) :
    readUnit choice (.outside pending,out) 34 =
      (flush choice pending out).map (fun more => (.inside [] false,more)) := by
  simp only [readUnit,show (34 : Unit16).val = 34 from rfl,beq_self_eq_true,↓reduceIte]
  cases flush choice pending out <;> rfl

theorem ordinary (h : ¬Boundary u) (choice : Choice) (pending : Units) (out : Tokens) :
    readUnit choice (.outside pending,out) u = some (.outside (u::pending),out) := by
  have notMark : punctuation u.val = none := by
    cases eq : punctuation u.val with
    | none => rfl
    | some t => exact False.elim (h (.inr (.inr ⟨t,(punctuation_exact u t).mp eq⟩)))
  have neq : (u.val == 34) = false := by
    simp; exact fun eq => h (.inl eq)
  have nonwhite : [9,10,13,32].contains u.val = false := by
    apply Bool.eq_false_iff.mpr
    exact fun a => h (.inr (.inl (List.contains_iff_mem.mp a)))
  simp only [readUnit,neq,nonwhite,notMark,Bool.false_eq_true,↓reduceIte]
  rfl

theorem bare_word (clear : ∀ u ∈ us, ¬Boundary u) (choice : Choice)
    (pending : Units) (out : Tokens) (xs : Units) :
    run choice (.outside pending,out) (us ++ xs) =
      run choice (.outside (us.reverse ++ pending),out) xs := by
  induction us generalizing pending with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append,run_cons,ordinary (clear u (by simp)),Option.bind_some]
    simpa using ih (fun w mem => clear w (by simp [mem])) (u::pending)

theorem boundary (sep : Delimited xs) (ok : flush choice pending out = some more) :
    run choice (.outside pending,out) xs = run choice (.outside [],more) xs := by
  cases xs with
  | nil => rw [run_nil,run_nil]; simp [finish,ok]; rfl
  | cons u xs =>
    rw [run_cons,run_cons]
    change Boundary u at sep
    rcases sep with q | space | ⟨t,p⟩
    · have eq : u = (34 : Unit16) := Fin.ext q
      subst u
      rw [quote,quote,ok]
      rfl
    · rw [white space,white space,ok]
      rfl
    · rw [mark p,mark p,ok]
      rfl

theorem keep (quote : u.val ≠ 34) (slash : u.val ≠ 92)
    (choice : Choice) (rev : Units) (out : Tokens) (xs : Units) :
    run choice (.inside rev false,out) (u :: xs) =
      run choice (.inside (u::rev) false,out) xs := by
  rw [run_cons]
  have zero : (u.val == 92) = false := by simp [slash]
  simp [readUnit,quote,zero]

theorem keepHex (hex : Hex u.val) (choice : Choice) (rev : Units) (out : Tokens) (xs : Units) :
    run choice (.inside rev false,out) (u :: xs) =
      run choice (.inside (u::rev) false,out) xs :=
  keep (by unfold Hex at hex; omega) (by unfold Hex at hex; omega) choice rev out xs

theorem escape (choice : Choice) (u : Unit16) (rev : Units) (out : Tokens) (xs : Units) :
    run choice (.inside rev false,out) (92 :: u :: xs) =
      run choice (.inside (u::92::rev) false,out) xs := rfl

theorem quoted (body : Body tail decoded) (choice : Choice) (rev : Units) (out : Tokens)
    (xs : Units) (source value : JSString) (spell : source.val = 34 :: (rev.reverse ++ tail))
    (text : Body (rev.reverse ++ tail) value.val) :
    run choice (.inside rev false,out) (tail ++ xs) =
      run choice (.outside [],.literal source (.string value) :: out) xs := by
  induction body generalizing rev with
  | close =>
    rw [List.cons_append,List.nil_append,run_cons]
    have original := (fromUnits_iff _ _).mpr spell
    have result := (fromUnits_iff _ value).mpr rfl
    simp [readUnit,show (34 : Unit16).val = 34 from rfl,original,text.decode,result]
  | plain allowed _ ih =>
    rw [List.cons_append,keep allowed.2.1 allowed.2.2]
    apply ih <;> simpa
  | escape _ _ _ ih =>
    rw [List.cons_append,List.cons_append,escape]
    apply ih <;> simpa
  | unicode digits _ ih =>
    obtain ⟨ha,hb,hc,hd,_⟩ := digits
    simp only [List.cons_append]
    rw [escape,keepHex ha,keepHex hb,keepHex hc,keepHex hd]
    apply ih <;> simpa

theorem complete (scan : Scan choice us ts) (out : Tokens) :
    run choice (.outside [],out) us = some (out.reverse ++ ts) := by
  induction scan generalizing out with
  | nil => simp [run_nil,finish,flush]
  | whitespace space next ih =>
    rw [run_cons,white space]
    exact ih out
  | @punctuation u tok xs ts mark' next ih =>
    rw [run_cons,mark mark']
    change run choice (.outside [],tok::out) xs = _
    simpa using ih (tok :: out)
  | @string tail _ _ source s body spell next ih =>
    rw [List.cons_append,run_cons,quote]
    change run choice (.inside [] false,out) (tail ++ _) = _
    rw [quoted body choice [] out _ source s spell body,ih]
    simp
  | @bare s v _ _ form sep next ih =>
    rw [bare_word form.clear,List.append_nil]
    have flushed : flush choice s.val.reverse out = some (.literal s v :: out) := by
      simp [flush,form.nonempty,form.token]
    rw [boundary sep flushed,ih]
    simp

/-- Locate the first unescaped closing quote and recover the exact
spelling and decoded value of the token emitted at this transition. -/
theorem inside {rev : Units} {escaped : Bool} {out : Tokens} {xs : Units}
    (ok : run choice (.inside rev escaped,out) xs = some final) :
    ∃ head rest source value, xs = head ++ rest ∧
      source.val = 34 :: (rev.reverse ++ head) ∧ Body (rev.reverse ++ head) value.val ∧
      run choice (.outside [],.literal source (.string value) :: out) rest = some final := by
  induction xs generalizing rev escaped with
  | nil => contradiction
  | cons u xs ih =>
    rw [run_cons] at ok
    by_cases close : (!escaped && u.val == 34) = true
    · have step : readUnit choice (.inside rev escaped,out) u =
          (do
            let body := (u :: rev).reverse
            let source ← fromUnits (34 :: body)
            let value ← fromUnits (← decodeStringTail body)
            return (.outside [],.literal source (.string value) :: out)) := by
        simp only [readUnit,close,↓reduceIte]
      rw [step] at ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,⟨source,spell,decoded,body,value,text,rfl⟩,next⟩ := ok
      refine ⟨[u],xs,source,value,rfl,?_,?_,next⟩
      · simpa using (fromUnits_iff _ _).mp spell
      · have v := (fromUnits_iff _ _).mp text
        rw [v]
        simpa using decode_sound body
    · simp only [readUnit,close,Option.pure_def] at ok
      obtain ⟨head,rest,source,value,rfl,spell,body,next⟩ := ih ok
      exact ⟨u :: head,rest,source,value,rfl,by simpa using spell,by simpa using body,next⟩

def Emitted (choice : Choice) (us : Units) (out final : Tokens) : Prop :=
  ∃ ts, final = out.reverse ++ ts ∧ Scan choice us ts

theorem unflush (sep : Delimited xs) (flushed : flush choice pending out = some more)
    (next : Emitted choice xs more final) :
    Emitted choice (pending.reverse ++ xs) out final := by
  obtain ⟨ts,eq,scan⟩ := next
  by_cases empty : pending = []
  · subst pending
    change some out = some more at flushed
    cases flushed
    exact ⟨ts,eq,scan⟩
  · simp [flush,empty,Option.bind_eq_some_iff] at flushed
    obtain ⟨tok,read,rfl⟩ := flushed
    obtain ⟨source,v,spell,rfl,form⟩ := bare_sound read
    rw [← spell]
    exact ⟨_,by simpa using eq,.bare form sep scan⟩

theorem sound (xs : Units) (pending : Units) (out : Tokens)
    (ok : run choice (.outside pending,out) xs = some final) :
    Emitted choice (pending.reverse ++ xs) out final := by
  cases xs with
  | nil =>
    rw [run_nil] at ok
    simp [finish] at ok
    obtain ⟨more,eq,rfl⟩ := ok
    exact unflush (xs := []) trivial eq ⟨[],by simp,.nil⟩
  | cons u xs =>
    rw [run_cons] at ok
    by_cases sep : Boundary u
    · have delim : Delimited (u::xs) := sep
      rcases sep with q | space | ⟨tok,mark'⟩
      · have eq : u = (34 : Unit16) := Fin.ext q
        subst u
        rw [quote] at ok
        cases flushed : flush choice pending out with
        | none => simp [flushed] at ok
        | some more =>
          simp only [flushed,Option.map_some,Option.bind_some] at ok
          obtain ⟨head,rest,source,value,split,spell,body,tail⟩ := inside ok
          obtain ⟨ts,eq,scan⟩ := sound rest [] _ tail
          apply unflush delim flushed
          rw [split]
          exact ⟨_,by simpa using eq,.string body spell scan⟩
      · rw [white space] at ok
        cases flushed : flush choice pending out with
        | none => simp [flushed] at ok
        | some more =>
          simp only [flushed,Option.map_some,Option.bind_some] at ok
          obtain ⟨ts,eq,scan⟩ := sound xs [] _ ok
          exact unflush delim flushed ⟨ts,eq,.whitespace space scan⟩
      · rw [mark mark'] at ok
        cases flushed : flush choice pending out with
        | none => simp [flushed] at ok
        | some more =>
          simp only [flushed,Option.map_some,Option.bind_some] at ok
          obtain ⟨ts,eq,scan⟩ := sound xs [] _ ok
          exact unflush delim flushed ⟨_,by simpa using eq,.punctuation mark' scan⟩
    · rw [ordinary sep,Option.bind_some] at ok
      simpa using sound xs (u::pending) out ok
termination_by xs.length
decreasing_by all_goals simp_all <;> omega

theorem tokenize_exact (choice : Choice) (s : JSString) (tokens : Tokens) :
    tokenize choice s = some tokens ↔ Scan choice s.val tokens := by
  rw [run_tokenize]
  constructor
  · intro ok
    obtain ⟨ts,rfl,scan⟩ := sound _ _ _ ok
    exact scan
  · intro scan
    exact complete scan []

end Ecma262.Grammar.JSONText.Scanner
