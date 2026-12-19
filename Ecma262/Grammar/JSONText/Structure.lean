module

public import Ecma262.Runtime.JSONParse

@[expose] public section

namespace Ecma262.Grammar.JSONText
open Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSON.Parser
abbrev Tokens := List Parser.Token

/- ECMA-404 §§5–7. The lexical relation constrains literal tokens.
Only string literals occur in name position. The snoc rules retain
both duplicate members and their order in the source. -/
mutual
inductive Expression : Tokens → Tree → Prop where
  | literal : Expression [.literal s v] (.atom s v)
  | emptyArray : Expression [.leftSquare,.rightSquare] (.array [])
  | emptyObject : Expression [.leftBrace,.rightBrace] (.object [])
  | array (items : Elements xs ts) :
      Expression (.leftSquare :: xs ++ [.rightSquare]) (.array ts)
  | object (items : Members xs ps) :
      Expression (.leftBrace :: xs ++ [.rightBrace]) (.object ps)
inductive Elements : Tokens → List Tree → Prop where
  | first (value : Expression xs t) : Elements xs [t]
  | more (prior : Elements xs ts) (value : Expression ys t) :
      Elements (xs ++ .comma :: ys) (ts ++ [t])
inductive Members : Tokens → List (JSString × Tree) → Prop where
  | firstMember (value : Expression xs t) :
      Members (.literal s (.string k) :: .colon :: xs) [(k,t)]
  | nextMember (prior : Members xs ps) (value : Expression ys t) :
      Members (xs ++ .comma :: .literal s (.string k) :: .colon :: ys) (ps ++ [(k,t)])
end

namespace Structure

def feed (xs : Tokens) (st : Stack) := xs.foldlM consume st

theorem append (xs ys : Tokens) (s : Stack) :
    feed (xs ++ ys) s = (feed xs s).bind (feed ys) := List.foldlM_append ..

theorem literal (ctx : Context) (outer : List Context) (s : JSString) (v : Value)
    (room : ctx.acceptsValue) :
    feed [.literal s v] (ctx,outer) =
      (ctx.accept (.atom s v)).bind (fun c => some (c,outer)) := by
  cases ctx with
  | root => cases v <;> rfl
  | complete => contradiction
  | array _ phase => cases phase <;> first | contradiction | (cases v <;> rfl)
  | object _ phase => cases phase <;> first | contradiction | (cases v <;> rfl)

theorem open_array (ctx : Context) (outer : List Context) (room : ctx.acceptsValue) :
    consume (ctx,outer) .leftSquare = some (.array [] .start,ctx :: outer) := by
  simp [consume,room,guard]
theorem open_object (ctx : Context) (outer : List Context) (room : ctx.acceptsValue) :
    consume (ctx,outer) .leftBrace = some (.object [] .start,ctx :: outer) := by
  simp [consume,room,guard]

def ExprReads (xs : Tokens) (t : Tree) : Prop :=
  ∀ (ctx : Context) (outer : List Context), ctx.acceptsValue →
    feed xs (ctx,outer) = (ctx.accept t).bind (fun c => some (c,outer))

def ArrReads (xs : Tokens) (ts : List Tree) : Prop :=
  ∀ outer, feed xs (.array [] .start,outer) =
    some (.array ts.reverse .afterValue,outer)

def ObjReads (xs : Tokens) (ps : List (JSString × Tree)) : Prop :=
  ∀ outer, feed xs (.object [] .start,outer) =
    some (.object ps.reverse .afterValue,outer)

theorem reads (h : Expression xs t) : ExprReads xs t := by
  induction h using Expression.rec (motive_2 := fun xs ts _ => ArrReads xs ts)
      (motive_3 := fun xs ps _ => ObjReads xs ps) with
  | literal => exact fun ctx outer room => literal ctx outer _ _ room
  | emptyArray =>
    intro ctx outer room
    simp only [feed,List.foldlM_cons,open_array ctx outer room,Option.bind_eq_bind,Option.bind_some]
    simp [consume,closeContainer,bind]
  | emptyObject =>
    intro ctx outer room
    simp only [feed,List.foldlM_cons,open_object ctx outer room,Option.bind_eq_bind,Option.bind_some]
    simp [consume,closeContainer,bind]
  | array items ih =>
    intro ctx outer room
    rw [List.cons_append]
    change (consume (ctx,outer) .leftSquare).bind (feed _) = _
    rw [open_array ctx outer room,Option.bind_some,append,ih,Option.bind_some]
    simp [feed,consume,closeContainer,bind]
  | object items ih =>
    intro ctx outer room
    rw [List.cons_append]
    change (consume (ctx,outer) .leftBrace).bind (feed _) = _
    rw [open_object ctx outer room,Option.bind_some,append,ih,Option.bind_some]
    simp [feed,consume,closeContainer,bind]
  | first _ ih =>
    intro outer
    rw [ih _ _ rfl]
    rfl
  | more _ _ prior ih =>
    intro outer
    rw [append,prior,Option.bind_some,List.reverse_append]
    change feed _ (.array _ .needValue,outer) = _
    rw [ih _ _ rfl]
    rfl
  | firstMember _ ih =>
    intro outer
    change feed _ (.object [] (.needValue _),outer) = _
    rw [ih _ _ rfl]
    rfl
  | nextMember _ _ prior ih =>
    intro outer
    rw [append,prior,Option.bind_some,List.reverse_append]
    change feed _ (.object _ (.needValue _),outer) = _
    rw [ih _ _ rfl]
    rfl

/-- A name can occur initially or after a comma, never directly after a
value. The value type of each key is constrained by the token grammar. -/
inductive BeforeKey : Tokens → List (JSString × Tree) → Prop where
  | initial : BeforeKey [.leftBrace] []
  | next (prior : Members xs ps) : BeforeKey (.leftBrace :: xs ++ [.comma]) ps.reverse

inductive Frame : Context → Tokens → Prop where
  | root : Frame .root []
  | complete (doc : Expression xs t) : Frame (.complete t) xs
  | arrayStart : Frame (.array [] .start) [.leftSquare]
  | arrayAfter (items : Elements xs ts) : Frame (.array ts.reverse .afterValue) (.leftSquare :: xs)
  | arrayNext (items : Elements xs ts) :
      Frame (.array ts.reverse .needValue) (.leftSquare :: xs ++ [.comma])
  | objectStart : Frame (.object [] .start) [.leftBrace]
  | objectAfter (items : Members xs ps) : Frame (.object ps.reverse .afterValue) (.leftBrace :: xs)
  | objectNext (items : Members xs ps) :
      Frame (.object ps.reverse .needKey) (.leftBrace :: xs ++ [.comma])
  | colon (prior : BeforeKey xs rev) :
      Frame (.object rev (.needColon k)) (xs ++ [.literal s (.string k)])
  | value (prior : BeforeKey xs rev) :
      Frame (.object rev (.needValue k)) (xs ++ [.literal s (.string k),.colon])

inductive Prefix : Stack → Tokens → Prop where
  | initial (frame : Frame c xs) : Prefix (c,[]) xs
  | push (parent : Prefix (p,outer) xs) (frame : Frame c ys) :
      Prefix (c,p::outer) (xs ++ ys)

theorem Frame.accept (frame : Frame c xs) (expr : Expression ys t)
    (ok : c.accept t = some next) : Frame next (xs ++ ys) := by
  cases frame <;> simp [Context.accept] at ok
  all_goals subst next
  · exact .complete expr
  · exact .arrayAfter (.first expr)
  · rename_i prior
    simpa using Frame.arrayAfter (.more prior expr)
  · rename_i prior
    cases prior with
    | initial => exact .objectAfter (.firstMember expr)
    | next members => simpa using Frame.objectAfter (.nextMember members expr)

theorem Prefix.accept (pre : Prefix (c,outer) xs) (expr : Expression ys t)
    (ok : c.accept t = some next) : Prefix (next,outer) (xs ++ ys) := by
  cases pre with
  | initial frame => exact .initial (frame.accept expr ok)
  | push p frame => rw [List.append_assoc]; exact .push p (frame.accept expr ok)

theorem Frame.closeArray (frame : Frame (.array rev phase) xs)
    (close : phase = .start ∨ phase = .afterValue) :
    Expression (xs ++ [.rightSquare]) (.array rev.reverse) := by
  cases frame with
  | arrayStart => exact .emptyArray
  | arrayAfter items => simpa using Expression.array items
  | arrayNext => simp at close

theorem Frame.closeObject (frame : Frame (.object rev phase) xs)
    (close : phase = .start ∨ phase = .afterValue) :
    Expression (xs ++ [.rightBrace]) (.object rev.reverse) := by
  cases frame <;> simp at close
  · exact .emptyObject
  · rename_i items
    simpa using Expression.object items

def Local : Parser.Token → Prop
  | .comma | .colon | .literal .. => True
  | _ => False

theorem Frame.localStep (frame : Frame c xs)
    (localTok : Local tok) (ok : consume (c,outer) tok = some next) :
    ∃ d, next = (d,outer) ∧ Frame d (xs ++ [tok]) := by
  cases tok with
  | comma =>
    cases frame <;> simp [consume] at ok
    · exact ⟨_,ok.symm,.arrayNext ‹_›⟩
    · exact ⟨_,ok.symm,.objectNext ‹_›⟩
  | colon =>
    cases frame <;> simp [consume] at ok
    exact ⟨_,ok.symm,by simp; exact .value ‹_›⟩
  | literal s v =>
    by_cases room : c.acceptsValue
    · have run := literal c outer s v room
      simp [feed,ok] at run
      cases accept : c.accept (.atom s v) with
      | none => simp [accept] at run
      | some d =>
        simp [accept] at run
        exact ⟨d,run,frame.accept .literal accept⟩
    · cases frame <;> simp [Context.acceptsValue] at room
      all_goals cases v <;> simp [consume,Context.accept] at ok
      · exact ⟨_,ok.symm,.colon .initial⟩
      · exact ⟨_,ok.symm,.colon (.next ‹_›)⟩
  | _ => contradiction

theorem Prefix.localStep (pre : Prefix (c,outer) xs)
    (localTok : Local tok) (ok : consume (c,outer) tok = some next) :
    Prefix next (xs ++ [tok]) := by
  cases pre with
  | initial frame =>
    obtain ⟨_,rfl,h⟩ := frame.localStep localTok ok
    exact .initial h
  | push p frame =>
    obtain ⟨_,rfl,h⟩ := frame.localStep localTok ok
    rw [List.append_assoc]
    exact .push p h

theorem Prefix.close (pre : Prefix (c,outer) xs)
    (wrap : ∀ ys, Frame c ys → Expression (ys ++ [tok]) t)
    (ok : closeContainer outer t = some next) : Prefix next (xs ++ [tok]) := by
  cases pre with
  | initial => contradiction
  | @push p more _ _ _ parent frame =>
    cases a : p.accept t with
    | none => simp [closeContainer,a] at ok
    | some d =>
      simp [closeContainer,a] at ok
      subst next
      rw [List.append_assoc]
      exact parent.accept (wrap _ frame) a

theorem step (pre : Prefix st xs) (ok : consume st tok = some next) :
    Prefix next (xs ++ [tok]) := by
  obtain ⟨c,outer⟩ := st
  cases tok with
  | leftSquare =>
    cases room : c.acceptsValue <;> simp [consume,guard,room] at ok
    · contradiction
    subst next
    exact .push pre .arrayStart
  | leftBrace =>
    cases room : c.acceptsValue <;> simp [consume,guard,room] at ok
    · contradiction
    subst next
    exact .push pre .objectStart
  | rightSquare =>
    cases c with
    | array rev phase =>
      cases phase <;> first | contradiction |
        exact pre.close (fun _ frame => frame.closeArray (by simp)) ok
    | _ => contradiction
  | rightBrace =>
    cases c with
    | object rev phase =>
      cases phase <;> first | contradiction |
        exact pre.close (fun _ frame => frame.closeObject (by simp)) ok
    | _ => contradiction
  | _ => exact pre.localStep trivial ok

theorem steps (pre : Prefix st xs) (ok : feed ys st = some next) :
    Prefix next (xs ++ ys) := by
  induction ys generalizing st xs with
  | nil =>
    simp [feed] at ok
    subst next
    simpa using pre
  | cons tok ys ih =>
    cases first : consume st tok with
    | none => simp [feed,first] at ok
    | some s =>
      simp [feed,first] at ok
      simpa using ih (step pre first) ok

theorem exact_structure (tokens : Tokens) (tree : Tree) :
    tokens.foldlM consume (.root,[]) = some (.complete tree,[]) ↔ Expression tokens tree := by
  constructor
  · intro run
    have done := steps (.initial .root) (ys := tokens) run
    cases done with
    | initial frame => cases frame with | complete expr => exact expr
  · intro expr
    exact reads expr .root [] rfl

end Structure
end Ecma262.Grammar.JSONText
