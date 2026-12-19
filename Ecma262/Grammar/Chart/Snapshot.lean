module

public import Ecma262.Grammar.Tree

@[expose] public section

namespace Ecma262.Grammar.Chart

/-- A parameter environment after binding can contain a long chain of
closures passing the same flag down the grammar. Materialize each value
once on expansion. Table keys and retained derivations still see the
original function extensionally. -/
structure Snapshot where
  awaitFlag : Bool
  defaultFlag : Bool
  extended : Bool
  inFlag : Bool
  namedCaptures : Bool
  pattern : Bool
  returnFlag : Bool
  sep : Bool
  tagged : Bool
  unicodeMode : Bool
  unicodeSets : Bool
  usingFlag : Bool
  yieldFlag : Bool

def Snapshot.pack (env : Env) : Snapshot :=
  ⟨env .Await,env .Default,env .Extended,env .In,env .NamedCaptureGroups,
    env .Pattern,env .Return,env .Sep,env .Tagged,env .UnicodeMode,env .UnicodeSetsMode,
    env .Using,env .Yield⟩

def Snapshot.read (s : Snapshot) : Env
  | .Await => s.awaitFlag
  | .Default => s.defaultFlag
  | .Extended => s.extended
  | .In => s.inFlag
  | .NamedCaptureGroups => s.namedCaptures
  | .Pattern => s.pattern
  | .Return => s.returnFlag
  | .Sep => s.sep
  | .Tagged => s.tagged
  | .UnicodeMode => s.unicodeMode
  | .UnicodeSetsMode => s.unicodeSets
  | .Using => s.usingFlag
  | .Yield => s.yieldFlag

theorem Snapshot.materialize (env : Env) : (Snapshot.pack env).read = env := by
  funext p
  cases p <;> rfl

end Ecma262.Grammar.Chart
