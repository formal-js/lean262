module

public import Ecma262.Runtime.JSONAgreement.Containers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAgreement
open Grammar JSONScript Series

variable {tokens innerTokens stop : Stream} {l r t : Token}

private theorem atomBegin (ok : Prefix.atom (t.text.map Fin.val)) :
    Begin (t :: tokens) := by
  refine ⟨_,_,rfl,?_,?_,?_,?_⟩
  all_goals intro bad;rw [bad] at ok;contradiction

private theorem atomItem (p : Piece {} (.literal source v) tokens)
    (clean : Lexical.Clean tokens) (endAt : Follows stop) : Item false tokens stop := by
  have val := atom_value p clean endAt
  refine ⟨?_,val.stops,val.unique⟩
  cases p with
  | null _ parse | boolean _ parse | number _ parse | string _ _ parse =>
    obtain ⟨d⟩ := parse
    exact atomBegin (Prefix.recognized (by decide) (clean _ (.head _)) d).1
  | negative sign _ _ _ =>
    exact ⟨_,_,rfl,by rw [sign]; decide⟩

private theorem openingItem (left : l.text.map Fin.val = startWord obj)
    (right : r.text.map Fin.val = close obj)
    (clean : Lexical.Clean (l :: (tokens ++ [r]))) (endAt : Follows stop)
    (contents : tokens = [] ∨ Expected obj (r :: stop) (tokens ++ r :: stop)) :
    Item false (l :: (tokens ++ [r])) stop := by
  have closing : Closing obj (r :: stop) := ⟨_,_,rfl,right⟩
  have result : ValueAt (l :: (tokens ++ [r])) stop := by
    apply Series.value left (clean _ (.head _)) endAt
    rcases contents with rfl|parts
    · exact empty_result closing
    · exact full_result parts closing
  exact ⟨⟨l,_,rfl,by rw [left];cases obj <;> decide⟩,result.stops,result.unique⟩

def Uniform (obj : Bool) (xs : JSONText.Tokens) :=
  ∀ ts, Correspond {} xs ts → Lexical.Clean ts →
  ∀ rest, Follows rest → Expected obj rest (ts ++ rest)

private theorem followed (comma : t.text.map Fin.val = [44]) (tail : Stream) :
    Follows (t :: tail) := ⟨_,_,rfl,.inr (.inl (point comma))⟩

private theorem series_prepend (prior : Uniform obj xs) (before : Correspond {} xs tokens)
    (comma : t.text.map Fin.val = [44]) (clean : Lexical.Clean tokens)
    (last : Item obj innerTokens stop) :
    Expected obj stop ((tokens ++ t :: innerTokens) ++ stop) := by
  have prev := prior _ before clean _ (followed comma (innerTokens ++ stop))
  rw [List.append_assoc,List.cons_append]
  exact prev.prepend comma (.last last)

private theorem drop (ok : Lexical.Clean (t :: ts)) : Lexical.Clean ts :=
  fun _ m => ok _ (.tail _ m)

/-- Every ECMA-404 expression has a unique refined interpretation at
an assignment-expression site. Both list inductions carry the entire
following stream, including the next delimiter and any outer lists. -/
theorem item (expr : JSONText.Expression xs tree) (align : Correspond {} xs tokens)
    (clean : Lexical.Clean tokens) (endAt : Follows stop) : Item false tokens stop := by
  induction expr using JSONText.Expression.rec
      (motive_2 := fun xs _ _ => Uniform false xs)
      (motive_3 := fun xs _ _ => Uniform true xs)
      generalizing tokens stop with
  | literal => exact atomItem align.one clean endAt
  | emptyArray =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark with
    | leftSquare left =>
      cases rest.one with
      | rightSquare right =>
        exact openingItem (obj := false) (tokens := []) left right clean endAt (.inl rfl)
  | emptyObject =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark with
    | leftBrace left =>
      cases rest.one with
      | rightBrace right =>
        exact openingItem (obj := true) (tokens := []) left right clean endAt (.inl rfl)
  | array _ ih =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark with
    | leftSquare left =>
      obtain ⟨_,_,rfl,inside,last⟩ := rest.split
      cases last.one with
      | rightSquare right =>
        refine openingItem (obj := false) left right clean endAt (.inr ?_)
        simp only [List.singleton_append] at clean
        exact ih _ inside (Lexical.clean_append (drop clean)).1 _
          ⟨_,_,rfl,.inr (.inr (.inl (point right)))⟩
  | object _ ih =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark with
    | leftBrace left =>
      obtain ⟨_,_,rfl,inside,last⟩ := rest.split
      cases last.one with
      | rightBrace right =>
        refine openingItem (obj := true) left right clean endAt (.inr ?_)
        simp only [List.singleton_append] at clean
        exact ih _ inside (Lexical.clean_append (drop clean)).1 _
          ⟨_,_,rfl,.inr (.inr (.inr (point right)))⟩
  | first _ ih =>
    intro ts h ok rest ends
    exact .last (ih h ok ends)
  | more _ _ prior last =>
    intro ts h ok rest ends
    obtain ⟨_,_,rfl,before,after⟩ := h.split
    obtain ⟨_,_,rfl,mark,restAfter⟩ := after.head
    cases mark with
    | comma comma =>
      obtain ⟨a,b⟩ := Lexical.clean_append ok
      exact series_prepend prior before comma a (last restAfter (drop b) ends)
  | firstMember _ ih =>
    intro ts h ok rest ends
    obtain ⟨_,_,rfl,key,rest⟩ := h.head
    cases key with
    | string _ _ parse =>
      obtain ⟨_,_,rfl,mark,after⟩ := rest.head
      cases mark with
      | colon colon =>
        have val := ih after (drop (drop ok)) ends
        exact .last (member (quoted (ok _ (.head _)) parse) colon ⟨val.stops,val.unique⟩)
  | nextMember _ _ prior last =>
    intro ts h ok rest ends
    obtain ⟨_,_,rfl,before,after⟩ := h.split
    obtain ⟨_,_,rfl,mark,restAfter⟩ := after.head
    cases mark with
    | comma comma =>
      obtain ⟨_,_,rfl,key,following⟩ := restAfter.head
      cases key with
      | string _ _ parse =>
        obtain ⟨_,_,rfl,mark,literal⟩ := following.head
        cases mark with
        | colon colon =>
          obtain ⟨a,b⟩ := Lexical.clean_append ok
          have val := last literal (drop (drop (drop b))) ends
          exact series_prepend prior before comma a (member
            (quoted (b _ (.tail _ (.head _))) parse) colon ⟨val.stops,val.unique⟩)

theorem unique_body (choice : NumericText.Choice) (s : JSString) (tree : JSON.Tree) :
    UniqueBody choice s tree := by
  intro xs ts rp _ expr aligned clean right
  have follow : Follows [rp] := ⟨rp,[],rfl,.inl (point right)⟩
  have result := item expr aligned clean follow
  exact ValueAt.expression ⟨result.stops,result.unique⟩ right

end Ecma262.Runtime.JSONAgreement
