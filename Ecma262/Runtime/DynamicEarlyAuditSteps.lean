module

public import Ecma262.Runtime.DynamicEarlyAuditSlice
public import Ecma262.Runtime.DynamicEarlyAuditRoles

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace Slice

variable {outer goal : NT} {args : List Argument} {front whole pre : Grammar.Stream}
    {ts trailing after : Grammar.Stream} {bits marks : List Bool} {rs later : List SemicolonRole}

private theorem copy_inv (h : Steps c outer [] pre (t :: original) (t :: ts) (false :: bits)
    (r :: rs)) : ¬mandatory c outer [] pre t original ∧
      Steps c outer [] (pre ++ [t]) original ts bits rs := by
  generalize h1 : t :: original = src at h
  generalize h2 : t :: ts = dst at h
  cases h with
  | copy keep tail => cases h1; cases h2; exact ⟨keep,tail⟩

private theorem never (h : Steps c outer [] pre original ts (true :: true :: bits) rs) : False := by
  cases h

/-- Split a run of ASI decisions at the closing token. Keep the outer
suffix proof, since the parameter split must be followed by a body split. -/
theorem project_steps (s : Slice c outer goal args front whole w)
    (eq : whole = pre ++ ts) (len : bits.length = ts.length) (count : rs.length = ts.length)
    (steps : Steps c outer [] (front ++ pre) (written bits ts ++ w :: trailing)
      (ts ++ w :: after) (bits ++ false :: marks) (rs ++ actual :: later)) :
    Steps c goal args pre (written bits ts) ts bits rs ∧
      Steps c outer [] ((front ++ whole) ++ [w]) trailing after marks later := by
  induction bits using WellFounded.induction (measure List.length).wf generalizing pre ts rs with
  | h bits ih =>
  have inside : pre <+: whole := ⟨ts,eq.symm⟩
  cases bits with
  | nil =>
    cases ts <;> simp at len
    cases rs <;> simp at count
    rw [List.append_nil] at eq
    cases steps with
    | copy _ tail => exact ⟨.finish,by rw [eq]; exact tail⟩
  | cons bit bits =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases rs with
      | nil => contradiction
      | cons r rs =>
        simp only [List.length_cons,Nat.succ.injEq] at len count
        cases bit with
        | false =>
          simp only [written,List.cons_append] at steps ⊢
          obtain ⟨keep,tail⟩ := copy_inv steps
          rw [List.append_assoc] at tail
          have eq' : whole = (pre ++ [t]) ++ ts := by simp [eq]
          obtain ⟨a,b⟩ := ih bits (Nat.lt_succ_self _) eq' len count tail
          exact ⟨.copy (s.keep inside keep) a,b⟩
        | true =>
          cases bits with
          | nil =>
            cases ts <;> simp at len
            cases rs <;> simp at count
            simp only [written,List.cons_append,List.nil_append] at steps ⊢
            cases steps with
            | insert site tail =>
              refine ⟨s.final inside site,?_⟩
              rw [eq,List.append_assoc,List.append_assoc]
              rw [List.append_assoc] at tail
              exact tail
          | cons bit bits =>
            cases ts with
            | nil => contradiction
            | cons u us =>
              cases rs with
              | nil => contradiction
              | cons j js =>
                simp only [List.length_cons,Nat.succ.injEq] at len count
                cases bit <;> simp only [written,List.cons_append] at steps ⊢
                · cases steps with
                  | insert site tail =>
                    rw [List.append_assoc] at tail
                    have eq' : whole = (pre ++ [semi,u]) ++ us := by simp [eq]
                    obtain ⟨a,b⟩ := ih bits (by exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)) eq' len count tail
                    exact ⟨.insert (s.insert inside site) a,b⟩
                · exact (never steps).elim

theorem past_header (head : Grammar.Stream)
    (steps : Steps c outer [] pre (head ++ src) (head ++ ts)
      (List.replicate head.length false ++ bits) (List.replicate head.length .other ++ rs)) :
    Steps c outer [] (pre ++ head) src ts bits rs := by
  induction head generalizing pre with
  | nil => rw [List.append_nil]; exact steps
  | cons x head ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append] at steps
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (copy_inv steps).2

private theorem rcount (p : Parse c goal args ts) : (roles .other p).length = ts.length := by
  simpa using roles_count p .other

end Slice

namespace RawShape

variable {k : DynamicKind} {out : Grammar.Stream} {d : Parse c k.expressionGoal [] out}
    (s : RawShape c k out (root d).children)

theorem semicolons {pm bm : List Bool}
    (hp : pm.length = s.params.length) (hb : bm.length = s.body.length)
    (steps : Steps c k.expressionGoal [] []
      (s.paramFront ++ (written pm s.params ++
        s.right :: s.openBrace :: (written bm s.body ++ [s.closeBrace]))) out
      (List.replicate s.paramFront.length false ++ (pm ++ false :: false :: (bm ++ [false])))
      (roles .other d)) :
    (∃ p : Parse c .FormalParameters k.parameterFlags s.params,
      Steps c .FormalParameters k.parameterFlags [] (written pm s.params) s.params pm (roles .other p)) ∧
    (∃ b : Parse c k.bodyGoal k.bodyFlags s.body,
      Steps c k.bodyGoal k.bodyFlags [] (written bm s.body) s.body bm (roles .other b)) := by
  obtain ⟨p,b,eq⟩ := s.split_roles (d := d)
  rw [eq] at steps
  conv at steps => arg 6; rw [s.tokens]
  have head := Slice.past_header s.paramFront steps
  change Steps _ _ _ s.paramFront _ _ _ _ at head
  rw [←List.append_nil s.paramFront] at head
  obtain ⟨pa,next⟩ := s.paramsSlice.project_steps (pre := []) rfl hp (Slice.rcount p) head
  have after := (Slice.copy_inv next).2
  have e : ((s.paramFront ++ s.params) ++ [s.right]) ++ [s.openBrace] = s.bodyFront ++ [] := by
    simp [bodyFront]
  rw [e] at after
  exact ⟨⟨p,pa⟩,b,(s.bodySlice.project_steps (pre := []) (trailing := []) (after := [])
    (marks := []) (later := []) (actual := .other) rfl hb (Slice.rcount b) after).1⟩

end RawShape
end Ecma262.Runtime.DynamicEarlyAudit
