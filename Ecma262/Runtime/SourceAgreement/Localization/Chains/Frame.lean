module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Primary

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar Layouts Residual

def Frame.complete (f : Frame) := f.subject = .primary ∨ f.steps ≠ []

def weight (s : Step) : Int := if s.form = .arguments then 1 else 0
def calls : List Step → Int
  | [] => 0
  | s :: ss => calls ss + weight s

/-- A leading `new` is matched with an argument list or the dot of
`new.target`. Extra leading words indicate `NewExpression`. Extra
argument lists indicate `CallExpression`. -/
def Frame.balance (f : Frame) :=
  (f.constructors : Int) - (if f.subject = .target then 1 else 0) - calls f.steps

def Frame.marked (f : Frame) := f.steps.any Step.starts

structure Closed (ts : Stream) (f : Frame) (n : Int) : Prop where
  trace : Trace ts f
  complete : f.complete
  plain : f.marked = false
  count : f.balance = n

theorem Closed.ready (p : Closed ts f n) : f.ready :=
  p.complete.imp (fun e => by rw [e];decide) id

theorem Closed.bump (p : Closed ts f n) (k : spellingOf t = newWord) :
    Closed (t :: ts) f.bump (n+1) := by
  refine ⟨p.trace.bump k,p.complete,p.plain,?_⟩
  have h := p.count
  by_cases test : f.subject = .target <;> simp [Frame.balance,Frame.bump,test] at h ⊢ <;> omega

theorem Closed.append (p : Closed ts f n) (q : Trailer ys s) (no : s.starts = false) :
    Closed (ts ++ ys) (f.add s) (n-weight s) := by
  refine ⟨p.trace.add q (.inl p.ready),.inr (List.cons_ne_nil _ _),?_,?_⟩
  · change (s :: f.steps).any Step.starts = false
    rw [List.any_cons,no,Bool.false_or]
    exact p.plain
  · have k := p.count
    by_cases test : f.subject = .target <;> simp [Frame.balance,Frame.add,calls,test] at k ⊢ <;> omega

theorem Closed.arg (p : Closed ts f n) (body : Payload ys .arguments) :
    Closed (ts ++ ys) (f.add ⟨.arguments,false,ys.length⟩) (n-1) :=
  p.append ⟨rfl,⟨[],_,rfl,rfl,body⟩⟩ rfl

theorem primaryTrace (p : Licensed c .PrimaryExpression env ts rest xs) :
    Closed ts (Frame.start .primary) 0 := ⟨(primary p).trace,.inl rfl,rfl,rfl⟩

def atom (h : Head) (s : Step) := (Frame.start h).add s

def command (nt : NT) := Atom.call nt Holes.args
def primaryCall := command .PrimaryExpression
def memberCall := command .MemberExpression
def newCall := command .NewExpression
def superCall := command .SuperCall
def callCall := command .CallExpression
def optCall := command .OptionalExpression
def argumentCall := command .Arguments

theorem special (p : Seed [t] h) (ne : h ≠ .target) (q : Trailer ys s) (plain : s.starts = false) :
    Closed (t :: ys) (atom h s) (0 - weight s) := by
  refine ⟨p.trace.add q (.inl (.inl ne)),.inr (List.cons_ne_nil _ _),?_,?_⟩
  · simp [Frame.marked,atom,Frame.add,Frame.start,plain]
  · simp [Frame.balance,atom,Frame.add,Frame.start,calls,ne]

def Frame.atomic (f : Frame) :=
  f.subject != .primary && f.steps.length == 1

theorem notAtomic {f : Frame} {s : Step} (full : f.complete) : (f.add s).atomic = false := by
  rcases full with first|next
  · simp [Frame.atomic,Frame.add,first]
  · simp [Frame.atomic,Frame.add,next]

end Ecma262.Runtime.SourceAgreement.Localization.Chains
