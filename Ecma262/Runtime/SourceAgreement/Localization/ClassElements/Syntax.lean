module

public import Ecma262.Runtime.SourceAgreement.Localization.ClassElements.Headers

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ClassElements
open Grammar Layouts Nesting Enclosure

theorem semi (sep : label t = [59]) : Cut [t] :=
  ⟨[],t,[],rfl,.empty,.field (.inl sep) (pre := []) rfl rfl
    ((Summary.empty 1).hidden (by decide)) sep⟩

theorem initialized (p : Licensed c .Initializer env ts rest xs) (sep : label t = [59]) :
    Cut (ts ++ [t]) := by
  have s : Summary 2 0 ts := summary p rfl
  obtain ⟨row,m,f⟩ := layout rfl p
  change row ∈ [[Atom.word [61],.call .AssignmentExpression [.pass .In,.pass .Yield,.pass .Await]]] at m
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨u,_,rfl,w,_⟩ := Holes.stripWord f
  rw [←p.span] at s ⊢
  exact ⟨[],u,_,rfl,.empty,.field (.inr w) (semi := t) rfl s.balance (s.hidden (by decide)) sep⟩

theorem field (p : Licensed c .FieldDefinition env ts rest xs) (sep : label t = [59]) :
    Cut (ts ++ [t]) := by
  obtain ⟨row,m,f⟩ := layout rfl p
  change row ∈ [[Atom.call .ClassElementName [.pass .Yield,.pass .Await]],
    [.call .ClassElementName [.pass .Yield,.pass .Await],
      .call .Initializer [.on .In,.pass .Yield,.pass .Await]]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases f with
    | call _ h more =>
      cases more
      rw [←p.span]
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact Cut.prepend (key h) (semi sep)
  · cases f with
    | call _ h more =>
      cases more with
      | call _ k lastStep =>
        cases lastStep
        rw [←p.span]
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,List.append_assoc]
        exact Cut.prepend (key h) (initialized k sep)

/-- A proof language for the projected rows of the generated grammar.
A child with its own independent production is expanded only at a
single-call row. Argument flags and lexical assertions are preserved
by the underlying derivation. -/
inductive Shape (c : Config) : List Atom → Prop
  | empty : Shape c [.word [59]]
  | field : Shape c [.call .FieldDefinition args,.word [59]]
  | keyword (word : physical w = (0,14)) (rest : Shape c row) : Shape c (.word w :: row)
  | nested (rowsOK : ∀ row ∈ rows c nt, Shape c row) : Shape c [.call nt args]
  | key (rest : Shape c row) : Shape c (.call .ClassElementName args :: row)
  | getter (rest : Shape c row) : Shape c (.word [40] :: .word [41] :: row)
  | params (balanced : delta nt = 0) (rest : Shape c row) :
      Shape c (.word [40] :: .call nt args :: .word [41] :: row)
  | body (balanced : delta nt = 0) : Shape c [.word [123],.call nt args,.word [125]]

theorem Shape.cut (rule : Shape c row) (f : Fits c env row xs) : Cut (xs.flatMap Node.span) := by
  induction rule generalizing xs env with
  | empty =>
    obtain ⟨t,_,rfl,w,last⟩ := Holes.stripWord f
    cases last
    exact semi w
  | field =>
    cases f with
    | call _ lic more =>
      obtain ⟨t,_,rfl,w,last⟩ := Holes.stripWord more
      cases last
      exact ClassElements.field lic w
  | keyword w _ ih =>
    obtain ⟨t,_,rfl,k,more⟩ := Holes.stripWord f
    exact Cut.prepend (.keyword t (by rw [stamp,k]; exact w)) (ih more)
  | nested _ ih =>
    cases f with
    | call syn lic lastStep =>
      cases lastStep
      obtain ⟨_,m,matched⟩ := layout syn lic
      have p := ih _ m matched
      rw [lic.span] at p
      simpa only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] using p
  | key _ ih =>
    cases f with
    | call _ lic next =>
      exact Cut.prepend (ClassElements.key lic) (ih next)
  | getter _ ih =>
    obtain ⟨left,_,rfl,l,more⟩ := Holes.stripWord f
    obtain ⟨right,_,rfl,r,next⟩ := Holes.stripWord more
    simpa only [List.flatMap_cons,Node.span,List.cons_append,List.nil_append] using
      Cut.prepend (parameters left right [] l r
        (by rintro (_|⟨_,_⟩) _ _ eq <;> contradiction) rfl) (ih next)
  | params z _ ih =>
    obtain ⟨left,_,rfl,l,more⟩ := Holes.stripWord f
    cases more with
    | @call _ _ ts _ _ _ _ syn lic next =>
      obtain ⟨right,_,rfl,r,tail⟩ := Holes.stripWord next
      have p := parameters left right ts l r (nonnegative syn lic) ((summary lic syn).balance.trans z)
      simpa only [List.flatMap_cons,Node.span,List.cons_append,List.nil_append,
        List.append_assoc] using Cut.prepend p (ih tail)
  | body z =>
    obtain ⟨left,_,rfl,l,more⟩ := Holes.stripWord f
    cases more with
    | @call _ _ ts _ _ _ _ syn lic next =>
      obtain ⟨right,_,rfl,r,tail⟩ := Holes.stripWord next
      cases tail
      exact ClassElements.body left right ts l r (nonnegative syn lic) ((summary lic syn).balance.trans z)


set_option maxRecDepth 4096

theorem method_rows (m : row ∈ rows c .MethodDefinition) : Shape c row := by
  change row ∈ [_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .key (.params rfl (.body rfl))
  · apply Shape.nested
    intro r rule
    change r ∈ [_] at rule
    obtain rfl := List.mem_singleton.mp rule
    exact .keyword rfl (.key (.params rfl (.body rfl)))
  · apply Shape.nested
    intro r rule
    change r ∈ [_] at rule
    obtain rfl := List.mem_singleton.mp rule
    exact .keyword rfl (.key (.params rfl (.body rfl)))
  · apply Shape.nested
    intro r rule
    change r ∈ [_] at rule
    obtain rfl := List.mem_singleton.mp rule
    exact .keyword rfl (.keyword rfl (.key (.params rfl (.body rfl))))
  · exact .keyword rfl (.key (.getter (.body rfl)))
  · exact .keyword rfl (.key (.params rfl (.body rfl)))

theorem element_rows (m : row ∈ rows c .ClassElement) : Shape c row := by
  change row ∈ [_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .nested (fun _ => method_rows)
  · exact .keyword rfl (.nested (fun _ => method_rows))
  · exact .field
  · exact .keyword rfl .field
  · apply Shape.nested
    intro r rule
    change r ∈ [_] at rule
    obtain rfl := List.mem_singleton.mp rule
    exact .keyword rfl (.body rfl)
  · exact .empty

theorem cut (p : Licensed c .ClassElement env ts rest xs) : Cut ts := by
  obtain ⟨_,m,f⟩ := layout rfl p
  rw [←p.span]
  exact (element_rows m).cut f

end Ecma262.Runtime.SourceAgreement.Localization.ClassElements
