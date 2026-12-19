module

public import Ecma262.Runtime.RegExpResultsAudit.State

@[expose] public section

namespace Ecma262.Runtime.RegExpResultsAudit
open RegExp (MatchRecord MatchResult)
open RegExpInstances (OrdinaryMethods)
open DestructuringAudit.Fresh (Ready data)
open PatternAudit.Output (put)
open TemplateAudit (Arrays Exact)
open RegExpResults
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj arr id fn : ObjectId} {c : Cell}
    {root h mid f : Heap} {s : JSString} {v : Value} {n i j t : Nat}
    {groups : Option ObjectId} {has : Bool} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

abbrev Capture := Option MatchRecord
abbrev Name := Option JSString

def Range (s : JSString) (cap : Capture) : Prop :=
  ∀ m, cap = some m → m.start ≤ m.stop ∧ m.stop ≤ s.val.length

def captured (s : JSString) : Capture → Value
  | none => .undefined
  | some m => .string (StringFn.interval s m.start m.stop)

/-- A name receives a write until its first participating occurrence,
inclusive. Later occurrences cannot participate and perform no named
write. This same column determines which index pairs are aliased. -/
structure Row where
  capture : Capture
  name : Name
  selected : Name

def step (seen : List JSString) (cap : Capture) (nm : Name) : List JSString :=
  match cap,nm with
  | some _,some x => seen ++ [x]
  | _,_ => seen

def select (seen : List JSString) : Name → Name
  | some x => if x ∈ seen then none else some x
  | none => none

def rows (seen : List JSString) : List Capture → List Name → List Row
  | c::cs,n::ns => ⟨c,n,select seen n⟩ :: rows (step seen c n) cs ns
  | _,_ => []

def participating : List Capture → List Name → List JSString
  | c::cs,n::ns => step [] c n ++ participating cs ns
  | _,_ => []

/-- Conditions on raw inputs. Named captures may repeat. The only
uniqueness condition concerns names whose capture actually participated. -/
structure Valid (s : JSString) (has : Bool) (cs : List Capture) (ns : List Name) : Prop where
  size : ns.length = cs.length
  ranges : ∀ x ∈ cs, Range s x
  names : ∀ x, some x ∈ ns → has = true
  unique : (participating cs ns).Nodup

def Within (s : JSString) (has : Bool) (row : Row) :=
  Range s row.capture ∧ (∀ x, row.selected = some x → has = true)

inductive Legal (s : JSString) (has : Bool) : List JSString → List Row → Prop where
  | nil : Legal s has seen []
  | cons {row : Row} {more : List Row} {seen : List JSString} :
      Within s has row →
      selectGroup seen row.name row.capture.isSome = some (step seen row.capture row.name,row.selected) →
      Legal s has (step seen row.capture row.name) more → Legal s has seen (row::more)

variable {cs : List Capture} {ns : List Name} {rs : List Row} {seen : List JSString}

theorem Legal.within (h : Legal s has seen rs) : ∀ row ∈ rs, Within s has row := by
  induction h with
  | nil => simp
  | cons ok _ _ ih => exact List.forall_mem_cons.mpr ⟨ok,ih⟩

theorem Valid.layout (valid : Valid s has cs ns)
    (disjoint : ∀ x ∈ participating cs ns, x ∉ seen) :
    Legal s has seen (rows seen cs ns) ∧ (rows seen cs ns).map Row.capture = cs ∧
      (rows seen cs ns).map Row.name = ns := by
  induction cs generalizing ns seen with
  | nil =>
    have := valid.size
    cases ns
    · exact ⟨.nil,rfl,rfl⟩
    · contradiction
  | cons a cs ih =>
    obtain ⟨size,range,names,uniq⟩ := valid
    cases ns with
    | nil => contradiction
    | cons b ns =>
      simp only [participating,List.nodup_append] at uniq
      obtain ⟨_,distinct,cross⟩ := uniq
      have avoid : ∀ x ∈ participating cs ns, x ∉ step seen a b := by
        intro x mem
        have old := disjoint x (List.mem_append_right _ mem)
        have new : x ∉ step [] a b := fun first => cross x first x mem rfl
        cases a <;> cases b <;> simp [step] at new ⊢ <;> first | exact old | exact ⟨old,new⟩
      obtain ⟨legal,caps,nms⟩ := ih (ns := ns) ⟨Nat.succ.inj size,
        fun x mem => range x (.tail _ mem),fun x mem => names x (.tail _ mem),distinct⟩ avoid
      rw [rows]
      refine ⟨.cons ⟨range a (.head _),?_⟩ ?_ legal,by simp [caps],by simp [nms]⟩
      · intro x eq
        cases b with
        | none => contradiction
        | some b => exact names b (.head _)
      · have ok := fun x mem => disjoint x (List.mem_append_left (participating cs ns) mem)
        change selectGroup seen b a.isSome = some (step seen a b,select seen b)
        cases a <;> cases b with
        | none => rfl
        | some b =>
          by_cases mem : b ∈ seen
          · simp_all [step,select,selectGroup,guard]
          · simp [step,select,selectGroup,mem]

end Ecma262.Runtime.RegExpResultsAudit
