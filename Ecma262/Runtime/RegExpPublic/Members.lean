module

public import Ecma262.Runtime.WeakConstructors.Installation
public import Ecma262.Runtime.PromiseAudit.Dispatch
public import Ecma262.Runtime.RealmStages.Remaining

@[expose] public section

namespace Ecma262.Runtime.RegExpPublic
open StandardObjects WeakConstructors

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

inductive Member where
  | escape | species | dotAll | exec | flags | global | hasIndices | ignoreCase | multiline
  | source | sticky | test | toString | unicode | unicodeSets | matchOne | matchAll
  | replace | search | split | next | compile
  deriving DecidableEq

namespace Member

def all := [escape,species,dotAll,exec,flags,global,hasIndices,ignoreCase,multiline,source,
  sticky,test,toString,unicode,unicodeSets,matchOne,matchAll,replace,search,split,next,compile]

theorem complete (m : Member) : m ∈ all := by cases m <;> decide

def target (r : Realm) : Member → ObjectId
  | .escape | .species => r.regExpConstructor
  | .next => r.regExpStringIteratorProto
  | _ => r.regExpProto

def name : Member → JSString
  | .escape => lit "escape"
  | .species => lit "get [Symbol.species]"
  | .dotAll => lit "get dotAll"
  | .exec => lit "exec"
  | .flags => lit "get flags"
  | .global => lit "get global"
  | .hasIndices => lit "get hasIndices"
  | .ignoreCase => lit "get ignoreCase"
  | .multiline => lit "get multiline"
  | .source => lit "get source"
  | .sticky => lit "get sticky"
  | .test => lit "test"
  | .toString => lit "toString"
  | .unicode => lit "get unicode"
  | .unicodeSets => lit "get unicodeSets"
  | .matchOne => lit "[Symbol.match]"
  | .matchAll => lit "[Symbol.matchAll]"
  | .replace => lit "[Symbol.replace]"
  | .search => lit "[Symbol.search]"
  | .split => lit "[Symbol.split]"
  | .next => lit "next"
  | .compile => lit "compile"

def position (r : Realm) : Member → Key
  | .species => .sym r.speciesSymbol
  | .matchOne => .sym r.matchSymbol
  | .matchAll => .sym r.matchAllSymbol
  | .replace => .sym r.replaceSymbol
  | .search => .sym r.searchSymbol
  | .split => .sym r.splitSymbol
  | .dotAll => key "dotAll"
  | .flags => key "flags"
  | .global => key "global"
  | .hasIndices => key "hasIndices"
  | .ignoreCase => key "ignoreCase"
  | .multiline => key "multiline"
  | .source => key "source"
  | .sticky => key "sticky"
  | .unicode => key "unicode"
  | .unicodeSets => key "unicodeSets"
  | m => .str m.name

def code : Member → Builtin
  | .escape => .regExpMethod .escape
  | .species => .species
  | .dotAll => .regExpMethod (.hasFlag 115)
  | .exec => .regExpMethod .exec
  | .flags => .regExpMethod .flags
  | .global => .regExpMethod (.hasFlag 103)
  | .hasIndices => .regExpMethod (.hasFlag 100)
  | .ignoreCase => .regExpMethod (.hasFlag 105)
  | .multiline => .regExpMethod (.hasFlag 109)
  | .source => .regExpMethod .source
  | .sticky => .regExpMethod (.hasFlag 121)
  | .test => .regExpMethod .test
  | .toString => .regExpMethod .toString
  | .unicode => .regExpMethod (.hasFlag 117)
  | .unicodeSets => .regExpMethod (.hasFlag 118)
  | .matchOne => .regExpMethod .matchOne
  | .matchAll => .regExpMethod .matchAll
  | .replace => .regExpMethod .replace
  | .search => .regExpMethod .search
  | .split => .regExpMethod .split
  | .next => .regExpMethod .iteratorNext
  | .compile => .regExpMethod .compile

def getter : Member → Bool
  | .species | .dotAll | .flags | .global | .hasIndices | .ignoreCase | .multiline
  | .source | .sticky | .unicode | .unicodeSets => true
  | _ => false

def arity : Member → Nat
  | .escape | .exec | .test | .matchOne | .matchAll | .search => 1
  | .compile | .replace | .split => 2
  | _ => 0

def descriptor (m : Member) (o : ObjectId) : Property :=
  if m.getter then ⟨.accessor (some o) none,false,true⟩ else Attributes.data {} (.object o)

def active (r : Realm) (m : Member) : Bool := m != .compile || r.browser

end Member

def Link (r : Realm) (h : Heap) (m : Member) (fn : ObjectId) :=
  own h (m.target r) (m.position r) = some (m.descriptor fn) ∧
  Entry r h fn m.code m.name m.arity false

def OrdinaryProto (h : Heap) (o parent : ObjectId) :=
  ∃ c, h.objects o = some c ∧ c.flavor = .ordinary ∧ c.typedArray = none ∧
    c.base.prototype = some parent ∧ c.base.extensible = true ∧
    c.regExpMatcher = false ∧ c.callable = false ∧ c.constructor = false ∧ c.undefinedSlots = []

/-- The standard bootstrap installs the legacy method in browser mode.
A host independently enabling optional features can use the links directly. -/
structure Installed (r : Realm) (h : Heap) : Prop where
  ctor : Entry r h r.regExpConstructor .regExpCtor (lit "RegExp") 2 true
  globalBinding : own h r.globalObject (key "RegExp") =
    some (Attributes.data {} (.object r.regExpConstructor))
  forward : own h r.regExpConstructor (key "prototype") = some (constant.data (.object r.regExpProto))
  backward : own h r.regExpProto (key "constructor") =
    some (Attributes.data {} (.object r.regExpConstructor))
  prototype : OrdinaryProto h r.regExpProto r.objectProto
  iterator : OrdinaryProto h r.regExpStringIteratorProto r.iteratorProto
  tag : own h r.regExpStringIteratorProto (.sym r.tagSymbol) =
    some (readOnly.data (.string (lit "RegExp String Iterator")))
  members : ∀ m : Member, m.active r → ∃ o, Link r h m o
  missing : r.browser = false → own h r.regExpProto (key "compile") = none

variable {r : Realm} {h : Heap} {m : Member} {fn : ObjectId}

theorem Link.code (link : Link r h m fn) : PromiseAudit.Code r h fn m.code := by
  obtain ⟨c,found,owner,op,callable,_⟩ := link.2.live
  exact ⟨c,found,op,owner,callable⟩

theorem Installed.method (ok : Installed r h) (m : Member) (on : m.active r) :
    ∃ fn, own h (m.target r) (m.position r) = some (m.descriptor fn) ∧
      PromiseAudit.Code r h fn m.code := by
  obtain ⟨fn,link⟩ := ok.members m on
  exact ⟨_,link.1,link.code⟩

end Ecma262.Runtime.RegExpPublic
