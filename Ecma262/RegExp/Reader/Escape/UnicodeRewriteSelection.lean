module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteText

@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed Respell.Mixed.Context
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {k : Context} {xs ys : Source} {slots : Slots}

def Unicode (flags : JSString) :=
  (flags.val.contains 117 || flags.val.contains 118) = true

def context (a : Bool) (flags : JSString) : Context :=
  ⟨a,true,flags.val.contains 118,by simp⟩

theorem unicode_text {flags s : JSString} (uni : Unicode flags) :
    text s (hasEitherUnicodeFlag (modeOf flags)) = UTF16.stringToCodePoints s := by
  unfold Unicode at uni
  unfold modeOf
  split
  · rfl
  split
  · rfl
  simp_all

theorem accepted_iff (uni : Unicode slots.flags)
    (parse : Escape.parses slots slots.source slots.pattern) (source : JSString) (tree : Node) :
    Escape.parses slots source tree ↔ accepted slots.annexB true (slots.flags.val.contains 118)
      true (UTF16.stringToCodePoints source) tree := by
  have distinct : ¬(slots.flags.val.contains 117 && slots.flags.val.contains 118) = true := by
    intro bad
    simp only [Escape.parses,ParsePattern,success] at parse
    rw [ite_eq_left bad] at parse
    exact parse
  simp only [Escape.parses,ParsePattern,success]
  rw [ite_eq_right distinct,unicode_text uni,show (slots.flags.val.contains 117 || _) = true from uni]
  simp

theorem transfer (uni : Unicode slots.flags) (ok : Ready slots)
    (full : (shape slots.annexB slots.pattern).isSome)
    (fork : Fork slots.pattern xs ys) (flat : Flat xs) (clear : Clear ys)
    (size : (slots.source.val.flatMap emit).length < 2^53) :
    UTF16.stringToCodePoints slots.source = xs ++ 124 :: ys ∧
      CanDisplay slots (escaped slots.source size) := by
  let k := context slots.annexB slots.flags
  have yes : accepted k.annex k.unicode k.sets true (UTF16.stringToCodePoints slots.source)
      slots.pattern := (accepted_iff uni ok.parsed _ _).mp ok.parsed
  obtain ⟨n,x,y,top,split,old,right,count,valid⟩ := invert (k := k) yes fork flat
  obtain ⟨z,built,new⟩ := assemble _ (escaped_term k) xs flat
  have rel : Rewrite k x z := ⟨old.toClean,new.toClean,_,old,new⟩
  rw [top] at count valid
  have accepts := rebuild built right valid count rel
  have printed := text_after split clear size
  refine ⟨split,?_,_,(accepted_iff uni ok.parsed _ _).mpr (printed.symm ▸ accepts),
    rel.aligned top rfl full⟩
  apply (UnicodeDisplay.literal_iff _ ok.flags).mpr
  · rw [printed];exact printable flat clear
  · rw [printed]
    obtain ⟨_,d,_⟩ := accepts
    exact UnicodeDisplay.closed (c := cfgN k _) k.main d

/-- The first branch can require any mixture of bare slashes and
line terminators. The unchanged right subtree can contain captures,
named or numeric backreferences, nested sets, lookaround and further
alternatives. The reader first rejects identity and then certifies the
pointwise spelling, before considering compression. -/
theorem picked (uni : Unicode slots.flags) (ok : Ready slots)
    (full : (shape slots.annexB slots.pattern).isSome)
    (fork : Fork slots.pattern xs ys) (flat : Flat xs) (bad : ¬Clear xs) (clear : Clear ys)
    (size : (slots.source.val.flatMap emit).length < 2^53) (budget : Nat) :
    (display slots budget).map Subtype.val = some (escaped slots.source size) := by
  obtain ⟨eq,pass⟩ := transfer uni ok full fork flat clear size
  obtain ⟨_,position⟩ := position eq flat clear size
  have no : ¬ Escape.literal slots.source slots.flags := by
    intro h
    have yes := UnicodeDisplay.necessary h
    rw [eq] at yes
    exact unprintable flat bad yes
  exact display_iff.mpr (.inl (displayOrCompact_of_display (pick_second ok position no pass budget)))

end Ecma262.RegExp.Reader.UnicodeRewrite
