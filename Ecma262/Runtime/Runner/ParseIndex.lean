module

public import Ecma262.Runtime.Runner.Parse
import Std.Data.TreeMap.Lemmas
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

@[expose] public section

namespace Ecma262.Runtime.Runner
open Grammar

/-- A hash selects a bucket only. A verdict remains dependent on all four
components of its parse request. Duplicate keys have list priority. -/
structure ParseIndex (entries : List Entry) where
  buckets : Std.TreeMap UInt64 (List Entry)
  exactBucket : ∀ k, buckets[k]?.getD [] = entries.filter (fun e => hash e.source == k)

namespace ParseIndex
variable {es : List Entry}

def empty : ParseIndex [] := ⟨{},by intro k; simp⟩

def push (idx : ParseIndex es) (e : Entry) : ParseIndex (e::es) :=
  let k := hash e.source
  ⟨idx.buckets.insert k (e :: idx.buckets[k]?.getD []),by
    intro i
    rw [Std.TreeMap.getElem?_insert]
    by_cases same : k = i
    · subst i
      simp [idx.exactBucket,k]
    · simp [same,idx.exactBucket,show hash e.source ≠ i from same]⟩

def build : (es : List Entry) → ParseIndex es
  | [] => empty
  | e::es => (build es).push e

def prepend (idx : ParseIndex es) : (prefixEntries : List Entry) → ParseIndex (prefixEntries ++ es)
  | [] => idx
  | e :: others => (idx.prepend others).push e

def query (idx : ParseIndex es) (cfg : Config) (goal : NT)
    (args : List Argument) (src : Source) : Option (Verdict cfg goal args src) :=
  lookup cfg goal args src (idx.buckets[hash src]?.getD [])

theorem query_eq (idx : ParseIndex es) (cfg : Config) (goal : NT)
    (args : List Argument) (src : Source) :
    idx.query cfg goal args src = lookup cfg goal args src es := by
  unfold query
  rw [idx.exactBucket]
  clear idx
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.filter_cons]
    split
    · rw [lookup,lookup,ih]
    · rename_i different
      have ne : e.source ≠ src := by
        intro eq
        simp [eq] at different
      rw [ih]
      simp [lookup,ne]

/-- Keep the original list equations available to kernel reduction.
Only compiled code substitutes the extensionally equal bucket lookup. -/
def find (_ : ParseIndex es) (cfg : Config) (goal : NT)
    (args : List Argument) (src : Source) : Option (Verdict cfg goal args src) :=
  lookup cfg goal args src es

@[csimp] theorem find_eq : @find = @query := by
  funext es idx cfg goal args src
  exact (idx.query_eq cfg goal args src).symm

end ParseIndex
end Ecma262.Runtime.Runner
