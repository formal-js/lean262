module

public import Ecma262.Runtime.JSONAgreement.Literal

@[expose] public section

namespace Ecma262.Runtime.JSONAgreement
open Grammar JSONScript SourceAgreement.Localization

namespace Prefix

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {k : Kind} {ts rest stop : Stream} {t : Token} {env : Env} {xs : List Node}

theorem opening (ok : Licensed {} nt env ts rest xs) (eq : ts ++ rest = t :: tail)
    (rows : (productions {} nt).all (fun r =>
        match r.rhs with | .word txt :: _ => txt == w | _ => false)) :
    t.text.map Fin.val = w := by
  obtain ⟨r,mem,_,_,d,_⟩ := ok
  have head := List.all_eq_true.mp rows _ mem
  split at head <;> try contradiction
  rename_i h
  rw [h,eq] at d
  cases d with
  | word spell _ => exact spell.trans (beq_iff_eq.mp head)

theorem make (follow : Follows stop) (first : Lexical.Starter t.text)
    (valid : begins k (t.text.map Fin.val))
    (literalEnd : k = .atom → tail = stop)
    (array : k = .array → Stops .ArrayLiteral (t :: tail) stop)
    (object : k = .object → Stops .ObjectLiteral (t :: tail) stop)
    (neg : k = .negative → Stops .UnaryExpression tail stop) :
    At k (t :: tail) stop := by
  refine ⟨follow,⟨_,_,rfl,valid,first⟩,?_,?_⟩
  · intro e nt part remaining kids known license eq
    cases nt <;> try contradiction
    case Identifier => exact (identifier first k valid license eq).elim
    case Literal =>
      obtain ⟨matchWord,rfl,_⟩ := literal first license eq
      have atom : k = .atom := by
        cases k with
        | atom => rfl
        | negative | array | object =>
          simp only [begins,beq_iff_eq] at valid
          rw [valid] at matchWord
          contradiction
      subst k
      exact ⟨rfl,literalEnd rfl⟩
    case ArrayLiteral =>
      have head := opening (w := [91]) license eq rfl
      rw [head] at valid
      have a : k = .array := by cases k <;> first | rfl | contradiction
      subst k
      exact ⟨rfl,array rfl license eq⟩
    case ObjectLiteral =>
      have head := opening (w := [123]) license eq rfl
      rw [head] at valid
      have a : k = .object := by cases k <;> first | rfl | contradiction
      subst k
      exact ⟨rfl,object rfl license eq⟩
  · rintro yes _ _ eq
    cases eq
    exact neg yes

theorem positive (follow : Follows stop) (first : Lexical.Starter t.text)
    (valid : atom (t.text.map Fin.val)) :
    At .atom ([t] ++ stop) stop ∧ Determined .UnaryExpression clear [t] stop := by
  have h : At .atom ([t] ++ stop) stop :=
    make follow first valid (fun _ => rfl) (by simp) (by simp) (by simp)
  refine ⟨h,h.unary (by decide) ?_⟩
  exact h.transfer rfl (fun _ => rfl) (literal_unique first)

theorem positive_value (follow : Follows stop) (first : Lexical.Starter t.text)
    (valid : atom (t.text.map Fin.val)) : ValueAt [t] stop := by
  obtain ⟨h,det⟩ := positive follow first valid
  exact h.value det

theorem negative_value {minus : Token} (follow : Follows stop)
    (sign : minus.text.map Fin.val = [45]) (clean : Lexical.Clean [minus,t])
    (valid : atom (t.text.map Fin.val)) : ValueAt [minus,t] stop := by
  obtain ⟨pos,det⟩ := positive follow (clean t (.tail _ (.head _))) valid
  have h : At .negative ([minus,t] ++ stop) stop := make follow (clean minus (.head _))
    (by rw [sign]; rfl) (by simp) (by simp) (by simp) (fun _ => pos.stops rfl)
  apply h.value
  have form {kids} (ok : Licensed {} .UnaryExpression clear [minus,t] stop kids) :
      ∃ ys, kids = [.terminal [minus],.production .UnaryExpression [t] clear ys] ∧
        Licensed {} .UnaryExpression clear [t] stop ys := by
    obtain ⟨r,row,_,_,d,rfl⟩ := ok
    have mem : r ∈ [⟨[],[.word [45],.call .UnaryExpression [.pass .Yield,.pass .Await]],.always⟩] :=
      h.row row d
    cases List.mem_singleton.mp mem
    cases d with
    | word _ child =>
      obtain ⟨_,eq,body⟩ := singleCall (ts := [t]) child
      have e : bindArgs {} clear [.pass .Yield,.pass .Await] = clear := by
        funext p; cases p <;> rfl
      rw [e] at body eq
      exact ⟨_,by rw [Derivation.forest,eq],body⟩
  have refined {ys n} (full : FullyRefines {} (.production .UnaryExpression [minus,t] clear
      [.terminal [minus], .production .UnaryExpression [t] clear ys]) n) :
      ∃ out, n = .production .UnaryExpression [minus,t] clear [.terminal [minus],out] ∧
        FullyRefines {} (.production .UnaryExpression [t] clear ys) out := by
    obtain ⟨_ | ⟨u,_ | ⟨v,_ | ⟨w,zs⟩⟩⟩,rfl,spans⟩ := family full.refines <;> try simp at spans
    have first : u = .terminal [minus] := mark full rfl (i := 0) rfl rfl
    subst u
    exact ⟨v,rfl,between full rfl (i := 1) rfl rfl⟩
  intro _ _ _ _ a b left right
  obtain ⟨_,rfl,p⟩ := form a
  obtain ⟨_,rfl,q⟩ := form b
  obtain ⟨_,rfl,u⟩ := refined left
  obtain ⟨_,rfl,v⟩ := refined right
  rw [det p q u v]

end Prefix

theorem atom_value (piece : Piece {} (.literal source v) ts)
    (clean : Lexical.Clean ts) (follow : Follows stop) : ValueAt ts stop := by
  cases piece with
  | null _ p | boolean _ p | string _ _ p | number _ p =>
    obtain ⟨parse⟩ := p
    have first := clean _ (.head _)
    exact Prefix.positive_value follow first (Prefix.recognized (by decide) first parse).1
  | negative sign _ _ p =>
    obtain ⟨parse⟩ := p
    exact Prefix.negative_value follow sign clean
      (Prefix.recognized (by decide) (clean _ (.tail _ (.head _))) parse).1

theorem atom_unique (doc : JSON.Parser.document choice s = some (.atom source v)) : Unique s := by
  apply reduce doc
  intro xs ts rp _ expr correspond clean right
  cases expr
  have follow : Follows [rp] := ⟨rp,[],rfl,.inl (point right)⟩
  exact (atom_value correspond.one clean follow).expression right

end Ecma262.Runtime.JSONAgreement
