module

public import Ecma262.Runtime.ObjectLists.Public
public import Ecma262.Runtime.EnumerationAudit.Immediate.Ordinary

@[expose] public section

namespace Ecma262.Runtime.ObjectLists
open ReferenceRecords Enumeration Enumeration.Immediate
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {δ : Dispatch} {r initial : Realm} {h : Heap} {o : ObjectId} {c : Cell}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem plain : PlainMethods dispatch := by
  intro α query c ok stack o
  have body := runtime_plain initial host policy opts query ok stack o
  cases tag : c.flavor <;> first
    | exact (by simpa only [ecmaDispatch,tag] using body)
    | cases query <;> simp only [ecmaDispatch,tag,Query.method,functionBody,ordinaryBody,Query.value]

theorem queried (ordinary : PlainMethods δ) (found : h.objects o = some c) (good : Plain c)
    (q : Query α) :
    method δ o q.method h = success (q.value c.base) h := by
  rw [←run_invoke]
  funext f out
  exact propext (plain_iff ordinary q found good)

theorem snapshot (found : h.objects o = some c) (good : Plain c) :
    method dispatch o .ownKeys h = success c.base.ownPropertyKeys h :=
  queried plain found good .snapshot

theorem descriptor (found : h.objects o = some c) (good : Plain c) (s : JSString) :
    method dispatch o (.own (.str s)) h = success (c.base.own (.str s)) h :=
  queried plain found good (.descriptor s)

theorem resume {p : Effect α} {value : α} (det : p h = success value h) (next : α → Effect β) :
    followed p next h = next value h := ReferenceRecords.followed_of_success det next

def names (base : Ordinary) (keys : List Key) :=
  (stringKeysOnly keys).filter fun s => (base.own (.str s)).any Property.enumerable

theorem included (base : Ordinary) (keys : List Key) (s : JSString) :
    s ∈ names base keys ↔ .str s ∈ keys ∧
      ∃ d, base.own (.str s) = some d ∧ d.enumerable = true := by
  rw [names,List.mem_filter,string_keys]
  cases base.own (.str s) <;> simp

theorem unique (base : Ordinary) : (names base base.ownPropertyKeys).Nodup :=
  (strings_unique (Invariants.ordinaryKeysUnique base)).filter _

theorem scan_keys (found : h.objects o = some c) (good : Plain c) (ks : List Key) (vs : List Value) :
    walk (collect dispatch r o .key) ks vs h =
      success (vs ++ (names c.base ks).map Value.string) h := by
  induction ks generalizing vs with
  | nil => simp [walk,names,stringKeysOnly]
  | cons k ks ih =>
    rw [walk]
    cases k with
    | sym => rw [collect,followed_success]; exact ih vs
    | str s =>
      have det := descriptor (initial := initial) (opts := opts) (host := host)
        (policy := policy) found good s
      have step : collect dispatch r o .key (.str s) vs h =
          success (if (c.base.own (.str s)).any Property.enumerable then vs ++ [.string s] else vs) h := by
        rw [collect,resume det]
        split <;> rfl
      rw [resume step,ih]
      cases test : (c.base.own (.str s)).any Property.enumerable <;>
        simp [names,stringKeysOnly,test]

/-- Plain objects can have arbitrary accessors. These three methods
complete the source phase without invoking a getter or reading any
prototype, regardless of inherited or shadowed names. -/
theorem plain_keys (found : h.objects o = some c) (good : Plain c) :
    entries dispatch r o .key h =
      success ((names c.base c.base.ownPropertyKeys).map Value.string) h := by
  rw [entries,resume (snapshot found good),scan_keys found good,List.nil_append]

theorem projection (found : h.objects o = some c) (good : Plain c) (symbols : Bool) :
    own dispatch r (.object o) symbols h = success (select symbols c.base.ownPropertyKeys) h := by
  rw [own,objectFor,followed_success,resume (snapshot found good)]

theorem as_strings (ks : List Key) :
    select false ks = (stringKeysOnly ks).map Value.string := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases k <;> simp [select,stringKeysOnly] at * <;> exact ih

theorem projection_append (flag : Bool) (a b : List Key) :
    select flag (a ++ b) = select flag a ++ select flag b := by simp [select]

theorem keep (flag : Bool) (ks : List Key) (k : Key) :
    keyValue k ∈ select flag ks ↔ k ∈ ks ∧
      (match k with | .str _ => flag = false | .sym _ => flag = true) := by
  induction ks with
  | nil => simp [select]
  | cons k' ks ih =>
    cases flag <;> cases k <;> cases k' <;> simp [select,keyValue] at * <;> grind

end Ecma262.Runtime.ObjectLists
