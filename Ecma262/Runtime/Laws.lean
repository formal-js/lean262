module

public import Ecma262.Runtime.Proxy

@[expose] public section

namespace Ecma262.Runtime
variable {δ : Dispatch} {h h' h'' : Heap} {p : Program α} {k : α → Program β}

theorem Runs.bind_normal (run : Runs δ h p h' (.ok a)) (rest : Runs δ h' (k a) h'' r) :
    Runs δ h (Program.bind p k) h'' r := by
  induction p generalizing h with
  | endWith outcome => cases run; exact rest
  | step op next ih =>
    cases run with
    | step cmd tail => exact .step cmd (ih _ tail rest)
  | saveGenerator g ctx task next _ ih =>
    cases run with
    | saveGenerator start tail => exact .saveGenerator start (ih _ tail rest)
  | startAsync ctx cap task next _ ih =>
    cases run with
    | startAsync start tail => exact .startAsync start (ih _ tail rest)
  | loop state body next _ ih =>
    cases run with
    | loop steps tail => exact .loop steps (ih _ tail rest)

theorem Runs.bind_abrupt (run : Runs δ h p h' (.error e)) :
    Runs δ h (Program.bind p k) h' (.error e) := by
  induction p generalizing h with
  | endWith outcome => cases run; exact .done
  | step op next ih =>
    cases run with
    | step cmd tail => exact .step cmd (ih _ tail)
  | saveGenerator g ctx task next _ ih =>
    cases run with
    | saveGenerator start tail => exact .saveGenerator start (ih _ tail)
  | startAsync ctx cap task next _ ih =>
    cases run with
    | startAsync start tail => exact .startAsync start (ih _ tail)
  | loop state body next _ ih =>
    cases run with
    | loop steps tail => exact .loop steps (ih _ tail)

theorem Runs.capture (run : Runs δ h p h' result) :
    Runs δ h p.capture h' (.ok result) := by
  induction p generalizing h with
  | endWith outcome => cases run; exact .done
  | step op next ih =>
    cases run with
    | step cmd tail => exact .step cmd (ih _ tail)
  | saveGenerator g ctx task next _ ih =>
    cases run with
    | saveGenerator start tail => exact .saveGenerator start (ih _ tail)
  | startAsync ctx cap task next _ ih =>
    cases run with
    | startAsync start tail => exact .startAsync start (ih _ tail)
  | loop state body next _ ih =>
    cases run with
    | loop steps tail => exact .loop steps (ih _ tail)

theorem interpret_bind (e : Eval α) (next : α → Eval β) :
    interpret (Eval.bind e next) = Program.bind (interpret e) (fun a => interpret (next a)) := by
  induction e with
  | done a => rfl
  | raise err => rfl
  | _ => simp only [Eval.bind,interpret, show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
                    Program.bind_assoc, *]

theorem ordinary_data_get (r : Realm) (o : ObjectId) (k : Key) (c : Cell)
    (found : h.objects o = some c) (ordinary : c.flavor = .ordinary)
    (data : c.base.own k = some ⟨.data v w,e,f⟩) (receiver : Value) :
    Runs (objectDispatch r) h (invoke o (.get k receiver)) h (.ok v) := by
  refine .step (.invoke found (body := ordinaryGet o k receiver) ?_ ?_) .done
  · simp [objectDispatch,ordinary,ordinaryBody]
  · refine .step (.invoke found (body := .done (c.base.own k)) ?_ .done) ?_
    · simp [objectDispatch,ordinary,ordinaryBody]
    · rw [data]; exact .done

theorem inherited_data_get (r : Realm) (o parent : ObjectId) (k : Key) (c pc : Cell)
    (found : h.objects o = some c) (pFound : h.objects parent = some pc)
    (ordinary : c.flavor = .ordinary) (ordinaryP : pc.flavor = .ordinary)
    (absent : c.base.own k = none) (proto : c.base.prototype = some parent)
    (data : pc.base.own k = some ⟨.data v w,e,f⟩) (receiver : Value) :
    Runs (objectDispatch r) h (invoke o (.get k receiver)) h (.ok v) := by
  refine .step (.invoke found (body := ordinaryGet o k receiver) ?_ ?_) .done
  · simp [objectDispatch,ordinary,ordinaryBody]
  · refine .step (.invoke found (body := .done none) ?_ .done) ?_
    · simp [objectDispatch,ordinary,ordinaryBody,absent]
    · refine .step (.invoke found (body := .done (some parent)) ?_ .done) ?_
      · simp [objectDispatch,ordinary,ordinaryBody,proto]
      · exact ordinary_data_get r parent k pc pFound ordinaryP data receiver

theorem revoked_get (r : Realm) (o : ObjectId) (k : Key) (c : Cell)
    (found : h.objects o = some c) (revoked : c.flavor = .proxy none) (receiver : Value) :
    Runs (objectDispatch r) h (invoke o (.get k receiver)) h (.error (.fault .typeError)) := by
  refine .step (.invoke found (body := .raise .typeError) ?_ .done) .done
  simp only [objectDispatch,revoked]
  rfl

end Ecma262.Runtime
