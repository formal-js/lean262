module

public import Ecma262.Runtime.DynamicEarlyAuditHeadLexemes
public import Ecma262.Runtime.DynamicEarlyAuditShapeOffsets

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode ASI UTF16

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {c : Config} {k : DynamicKind} {xs : List Node} {out : Grammar.Stream}
    {params : List JSString} {body : JSString}

namespace Head

def words : DynamicKind → Grammar.Stream
  | .normal => [⟨fn,false,[]⟩]
  | .generator => [⟨fn,false,[]⟩,⟨[42],false,[]⟩]
  | .asynchronous => [⟨async,false,[]⟩,⟨fn,false,[32]⟩]
  | .asyncGenerator => [⟨async,false,[]⟩,⟨fn,false,[32]⟩,⟨[42],false,[]⟩]

def tokens (k : DynamicKind) : Grammar.Stream :=
  words k ++ [⟨anon,false,[32]⟩,⟨[40],false,[]⟩]

def rest (s : DynamicSource k params body) : Source :=
  stringToCodePoints s.joined ++ [10,41,32,123] ++ stringToCodePoints s.bodyParse ++ [125]

theorem words_length (k : DynamicKind) : (words k).length = wordCount k := by cases k <;> rfl

theorem length (k : DynamicKind) : (tokens k).length = wordCount k + 2 := by cases k <;> rfl

private inductive Prefix (c : Config) : Source → Grammar.Stream → Source → Prop where
  | done : Prefix c src [] src
  | next : Reads c [] src t rem → Prefix c rem ts final → Prefix c src (t :: ts) final

private theorem Prefix.snoc (h : Prefix c src ts final) (read : Reads c [] final t rem) :
    Prefix c src (ts ++ [t]) rem := by
  induction h with
  | done => exact .next read .done
  | next earlier _ ih => exact .next earlier (ih read)

private theorem Prefix.extract (h : Prefix c src ts final)
    (lex : Lexed c g args prev false [] gs src actual (List.replicate ts.length false ++ bits)) :
    ∃ rem tail, actual = ts ++ tail ∧ Lexed c g args (prev ++ ts) false [] rem final tail bits := by
  induction h generalizing gs actual prev with
  | done => exact ⟨_,_,rfl,by rw [List.append_nil]; exact lex⟩
  | next read _ ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append] at lex
    obtain ⟨_,_,rfl,more⟩ := read lex
    obtain ⟨rem,tail,rfl,after⟩ := ih more
    rw [List.append_assoc,List.singleton_append] at after
    exact ⟨_,_,rfl,after⟩

private theorem Prefix.exact (h : Prefix c src ts final)
    {actual : Grammar.Stream} (len : actual.length = ts.length)
    (lex : Lexed c g args [] false [] gs src (actual ++ tail)
      (List.replicate actual.length false ++ bits)) :
    actual = ts ∧ ∃ rem, Lexed c g args ts false [] rem final tail bits := by
  rw [len] at lex
  obtain ⟨rem,_,eq,later⟩ := h.extract lex
  obtain ⟨front,rfl⟩ := List.append_inj eq len
  exact ⟨front,rem,later⟩

private theorem lead (s : DynamicSource k params body) :
    stringToCodePoints s.full =
      k.head.map single ++ 32 :: (anon ++ 40 :: rest s) := by
  rw [Grammar.DynamicEarlyAudit.full_points]
  simp only [anon,rest,List.append_assoc,List.cons_append,List.nil_append]

private theorem beforeParen (s : DynamicSource k params body) :
    Prefix c (stringToCodePoints s.full) (words k ++ [⟨anon,false,[32]⟩]) (40 :: rest s) := by
  rw [lead]
  have last := Prefix.next (read_anon (c := c) (rest s)) .done
  cases k with
  | normal =>
    exact .next (read_fn _ (p := 32) (.inl rfl) []) last
  | asynchronous =>
    exact .next (read_async _) (.next (Reads.space (read_fn _ (p := 32) (.inl rfl) [32])) last)
  | generator =>
    exact .next (read_fn _ (p := 42) (.inr rfl) []) (.next (read_star _) last)
  | asyncGenerator =>
    exact .next (read_async _) (.next (Reads.space (read_fn _ (p := 42) (.inr rfl) [32]))
      (.next (read_star _) last))

/-- Omitting the BindingIdentifier would put the token `anonymous`
where a left parenthesis is required. Both possibilities for the
optional production were preserved by rawShape. -/
theorem force (shape : RawShape c k out xs) (s : DynamicSource k params body)
    (lex : Lexed c k.expressionGoal [] [] false [] gs (stringToCodePoints s.full)
      (shape.before.flatMap Node.span ++ tail)
      (List.replicate (shape.before.flatMap Node.span).length false ++ bits)) :
    (shape.head.filter (·.symbol.isSome)).length = 1 ∧
    shape.before.flatMap Node.span = tokens k ∧
    ∃ rem, Lexed c k.expressionGoal [] (tokens k) false [] rem (rest s) tail bits := by
  have len := shape.param_offset
  unfold RawShape.paramStart at len
  have nonempty : (shape.head.filter (·.symbol.isSome)).length = 1 := by
    apply Classical.byContradiction
    intro missing
    have small := shape.small
    have eq := ((beforeParen s).exact (by rw [List.length_append,words_length]; simp only
      [List.length_cons,List.length_nil]; omega) lex).1
    have invalid : shape.left = ⟨anon,false,[32]⟩ := by
      simp only [RawShape.before,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        Node.span,List.append_nil] at eq
      have trailing := List.append_inj_right eq (by
        have e := congrArg List.length eq
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at e
        exact e)
      exact (List.cons.inj trailing).1
    have word := shape.leftWord
    rw [invalid] at word
    exact (by decide : anon.map Fin.val ≠ [40]) word
  have size : (shape.before.flatMap Node.span).length = (tokens k).length := by rw [length]; omega
  have seq : Prefix c (stringToCodePoints s.full) (tokens k) (rest s) := by
    simpa only [tokens,List.append_assoc,List.singleton_append] using
      ((beforeParen s).snoc (read_open (c := c) (rest s)))
  exact ⟨nonempty,seq.exact size lex⟩

end Head

namespace RawShape

variable (shape : RawShape c k out xs) (s : DynamicSource k params body)

/-- Input to the two fragment analyses after the assembled header.
Neither tokenization of a fragment is assumed. -/
theorem header (lex : Lexed c k.expressionGoal [] [] false [] gs
    (stringToCodePoints s.full) src marks)
    (steps : Steps c k.expressionGoal [] [] src out marks rs) :
    shape.before.flatMap Node.span = Head.tokens k ∧
    ∃ pm bm tail, pm.length = shape.params.length ∧ bm.length = shape.body.length ∧
      marks = List.replicate (shape.before.flatMap Node.span).length false ++
        (pm ++ false :: false :: (bm ++ [false])) ∧
      Lexed c k.expressionGoal [] (Head.tokens k) false [] tail (Head.rest s)
        (written pm shape.params ++ shape.right :: shape.openBrace ::
          (written bm shape.body ++ [shape.closeBrace]))
        (pm ++ false :: false :: (bm ++ [false])) := by
  obtain ⟨pm,bm,plen,blen,mask,source⟩ := shape.windows steps
  rw [mask,source] at lex
  obtain ⟨_,pre,tail,later⟩ := Head.force shape s lex
  exact ⟨pre,pm,bm,tail,plen,blen,mask,later⟩

theorem present (exactHead : shape.before.flatMap Node.span = Head.tokens k) :
    (shape.head.filter (·.symbol.isSome)).length = 1 := by
  have len := shape.param_offset
  rw [paramStart,exactHead,Head.length] at len
  omega

open SourceAgreement.Localization
private theorem name_at {head : List Node} {left : Token}
    (h : StartNodes c k head remaining)
    (yes : (head.filter (·.symbol.isSome)).length = 1)
    (eq : (head ++ [Node.terminal [left]]).flatMap Node.span = Head.tokens k) :
    left = ⟨[40],false,[]⟩ ∧ ∃ inner,
      head = ((Head.words k).map fun t => Node.terminal [t]) ++
        [.production .BindingIdentifier [⟨Head.anon,false,[32]⟩] (fragmentEnv c k.parameterFlags) inner] ∧
      Licensed c .BindingIdentifier (fragmentEnv c k.parameterFlags)
        [⟨Head.anon,false,[32]⟩] remaining inner := by
  cases h with
  | omitted keys => cases keys <;> contradiction
  | @named words ts _ inner keys valid =>
    obtain ⟨t,rfl,_⟩ := ForSites.name valid
    have count : words.length = (Head.words k).length := by cases keys <;> rfl
    have flat (ts : Grammar.Stream) :
        (ts.map fun u => Node.terminal [u]).flatMap Node.span = ts := by
      induction ts with
      | nil => rfl
      | cons u us ih => exact congrArg (u :: ·) ih
    simp only [List.flatMap_append,flat,List.flatMap_cons,List.flatMap_nil,Node.span,
      List.append_nil,List.append_assoc,List.singleton_append,Head.tokens] at eq
    obtain ⟨rfl,tail⟩ := List.append_inj eq count
    obtain ⟨rfl,more⟩ := List.cons.inj tail
    obtain rfl := (List.cons.inj more).1
    exact ⟨rfl,_,rfl,valid⟩

/-- Exact lexical and syntactic provenance of the non-operand child. -/
theorem anonymous_binding (exactHead : shape.before.flatMap Node.span = Head.tokens k) :
    shape.left = ⟨[40],false,[]⟩ ∧ ∃ inner,
      shape.head = ((Head.words k).map fun t => Node.terminal [t]) ++
        [.production .BindingIdentifier [⟨Head.anon,false,[32]⟩] (fragmentEnv c k.parameterFlags) inner] ∧
      Licensed c .BindingIdentifier (fragmentEnv c k.parameterFlags)
        [⟨Head.anon,false,[32]⟩]
        (shape.left :: (shape.params ++ shape.right :: shape.openBrace ::
          (shape.body ++ [shape.closeBrace]))) inner :=
  name_at shape.start (shape.present exactHead) exactHead

end RawShape

end Ecma262.Runtime.DynamicEarlyAudit
