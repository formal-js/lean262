module

public import Ecma262.RegExp.Compile

@[expose] public section

namespace Ecma262.RegExp

structure MatchRecord where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

structure MatchResult where
  stop : Nat
  captures : List (Option MatchRecord)
  deriving DecidableEq, Repr

def advanceStringIndex (s : JSString) (i : Nat) (unicode : Bool) : Nat :=
  if h : unicode = true ∧ i + 1 < s.val.length then
    i + (UTF16.codePointAt s ⟨i,by omega⟩).count
  else i + 1

def getStringIndex (s : JSString) (i : Nat) : Nat :=
  (((UTF16.scan s.val).take i).map UTF16.Read.count).sum

/-- Both members of a surrogate pair contribute to one decoded character. -/
def inputIndex : List UTF16.Read → Nat → Nat
  | [],_ => 0
  | r::rest,i => if i < r.count then 0 else 1 + inputIndex rest (i-r.count)

theorem inputIndex_le (rs : List UTF16.Read) (i : Nat) : inputIndex rs i ≤ rs.length := by
  induction rs generalizing i with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [inputIndex,List.length_cons]
    have := ih (i-r.count)
    split <;> omega

theorem scan_count_pos (us : Units) : ∀ r ∈ UTF16.scan us, 0 < r.count := by
  induction us using UTF16.scan.induct with
  | case1 => simp [UTF16.scan]
  | case2 u => simp [UTF16.scan,UTF16.readOne]
  | case3 u v rest h ih => simpa [UTF16.scan,h] using ih
  | case4 u v rest h ih =>
    simp only [UTF16.scan,h,dite_false,List.mem_cons]
    rintro r (rfl|mem)
    · simp [UTF16.readOne]
    · exact ih r mem

/-- The match start that RegExpBuiltinExec reports for a successful
attempt at lastIndex i. In full Unicode mode lastIndex is set to
GetStringIndex(string, inputIndex), so an index inside a surrogate pair
reports the start of the pair. -/
def matchStart (s : JSString) (unicode : Bool) (i : Nat) : Nat :=
  if unicode then getStringIndex s (inputIndex (UTF16.scan s.val) i) else i

theorem matchStart_bmp (s : JSString) (i : Nat) : matchStart s false i = i := rfl

theorem matchStart_zero (s : JSString) (unicode : Bool) : matchStart s unicode 0 = 0 := by
  unfold matchStart
  split
  · cases hs : UTF16.scan s.val with
    | nil => simp [inputIndex,getStringIndex,hs]
    | cons r rest =>
      have pos := scan_count_pos s.val r (by simp [hs])
      simp [inputIndex,pos,getStringIndex]
  · rfl

def text (s : JSString) (unicode : Bool) : Grammar.Source :=
  if unicode then UTF16.stringToCodePoints s else s.val.map UTF16.single

def characters : (m : Mode) → JSString → List m.Character
  | .bmp,s => s.val
  | .unicode,s | .unicodeSets,s => UTF16.stringToCodePoints s

def position (m : Mode) (s : JSString) (i : Nat) (h : i ≤ s.val.length) :
    Fin ((characters m s).length+1) :=
  match m with
  | .bmp => ⟨i,Nat.lt_succ_of_le h⟩
  | .unicode | .unicodeSets => ⟨inputIndex (UTF16.scan s.val) i, by
    change inputIndex _ _ < ((UTF16.scan s.val).map UTF16.Read.point).length + 1
    rw [List.length_map]
    exact Nat.lt_succ_of_le (inputIndex_le _ _)⟩

def convertMatch (s : JSString) (unicode : Bool) (matched : MatchState n) : MatchResult :=
  let convert := if unicode then getStringIndex s else id
  ⟨convert matched.index, matched.captures.map (fun r =>
    r.map fun x => ⟨convert x.start,convert x.stop⟩)⟩

def validFlags (flags : JSString) : Bool :=
  decide flags.val.Nodup && flags.val.all [100,103,105,109,115,117,118,121].contains

def modeOf (flags : JSString) : Mode :=
  if flags.val.contains 118 then .unicodeSets
  else if flags.val.contains 117 then .unicode else .bmp

structure Slots where
  source : JSString
  flags : JSString
  pattern : Grammar.Node
  annexB : Bool

/-- The start index reported for a match found at lastIndex i, using the
full Unicode mode of the original flags. -/
abbrev Slots.start (slots : Slots) (s : JSString) (i : Nat) : Nat :=
  matchStart s (hasEitherUnicodeFlag (modeOf slots.flags)) i

def Slots.record (slots : Slots) : Record (modeOf slots.flags) :=
  ⟨slots.flags.val.contains 105,slots.flags.val.contains 109,slots.flags.val.contains 115,
    countLeftCapturingParensWithin slots.pattern⟩

def finishMatch (s : JSString) (unicode : Bool) (result : MatcherResult n) :
    Option (Option MatchResult) :=
  match result with
  | none => some none
  | some (.error _) => none
  | some (.ok state) => some (some (convertMatch s unicode state))

/-- The outer option is defined only on compiled patterns and an in-range
start index with no failed assertion. The inner option is the ECMAScript matcher result. -/
noncomputable def matchAt (slots : Slots) (s : JSString) (i : Nat) :
    Option (Option MatchResult) := do
  let m := modeOf slots.flags
  let matcher ← compile slots.pattern slots.annexB slots.record
  if h : i ≤ s.val.length then
    let index := position m s i h
    let out := matcher (characters m s) index.val (Nat.le_of_lt_succ index.isLt)
    finishMatch s (hasEitherUnicodeFlag m) out
  else none

end Ecma262.RegExp
