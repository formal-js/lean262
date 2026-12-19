import Ecma262.Runtime.ModuleEarlyAudit
import Ecma262.Runtime.SourceTest

namespace Checks.ModuleEarlyAudit
open Ecma262 Grammar SourceCode Runtime.SourceTest Runtime.ModuleEarlyAudit

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def allowed (text : String) : Bool :=
  (checkTree .module (fun _ => true) {} (source text)).isSome

theorem checked (text : String) :
    allowed text = true ↔ ∃ n m, Accepted .module {} (source text) n ∧
      Tables n m (partitionExports m.imports m.exports) := by
  simp only [allowed,Option.isSome_iff_exists,check_some]
  constructor
  · rintro ⟨_,n,ok,_⟩
    obtain ⟨m,props⟩ := accepted ok
    exact ⟨_,_,ok,props⟩
  · rintro ⟨_,_,ok,_⟩
    exact ⟨_,_,ok,rfl⟩

-- Name lookup is independent of order. Duplicates compare decoded strings.
#guard allowed "export {a as b, a as c}; let a;"
#guard !allowed "export {a as b, a as '\\u0062'}; let a;"
#guard !allowed "export {x}; {let x;}"
#guard allowed "export {x}; {var x;}"
#guard !allowed "export {x}; {var x;} let x;"
#guard !allowed "import {a as x} from 'a';import x from 'b';"
#guard !allowed "import {a as x} from 'a';{var x;}"
#guard !allowed "export * as x from 'a';export {z as x} from 'b';"
#guard allowed "export * from 'a';export * from 'a';"
#guard allowed "export default class C{}export {C};"
#guard !allowed "export default function f(){}export {f as default};"

-- Identifier restrictions are on local references and bindings.
#guard allowed "export {'x' as 'a b',default as class} from 's';"
#guard !allowed "var x; export {'x' as y};"
#guard !allowed "import {x as eval} from 's';"
#guard allowed "import {class as x} from 's'; x=1;"
#guard allowed "import * as x from 's'; x=()=>1;"
#guard !allowed "import {x} from 's'; eval=x;"

-- ModuleExportName has a Unicode restriction absent on request strings.
#guard !allowed "export {'\\uD800' as ok} from 's';"
#guard !allowed "export * as '\\uDC00' from 's';"
#guard !allowed "import {'\\uDC00' as x} from 's';"
#guard allowed "export * as '\\uD83D\\uDE00' from '\\uD800';"
#guard allowed "import 's' with {'\\uDC00':'\\uD800'};"
#guard !allowed "import 's' with {type:'x','\\u0074ype':'y'};"
#guard !allowed "export * from 's' with {a:'x',a:'x'};"

-- Resource declarations may be referenced by name in an export list.
#guard allowed "using x = null; export {x};"
#guard allowed "await using x = null; export {x};"
#guard !allowed "export using x = null;"
#guard !allowed "export await using x = null;"

open Runtime

-- Disentangle grammar terminals from IdentifierNames and references
-- captured by arrow functions from names inside ordinary functions.
#guard !allowed "export default ()=>super.x;"
#guard !allowed "export default ()=>new.target;"
#guard allowed "export default function(){return new.target;}"
#guard !allowed "export default o.#x;"
#guard allowed "export default class {#x;m(){return this.#x;}}"
#guard !allowed "a:b:while(1){continue missing;}"
#guard !allowed "a:b:while(1){a:;}"
#guard allowed "export {super as await} from 'm';"

private def tla (text : String) := checkTree .module ModuleBody.containsAwait {} (source text)
#guard tla "export {await as super} from 'm';" == some false
#guard tla "export default async()=>await 1;" == some false
#guard tla "export default await 1;" == some true
#guard tla "await using resource=null;" == some true
#guard tla "export class C{[await k](){}}" == some true

private def partition (text : String) (requests : List ModuleRequest) (expected : ExportPartition) :=
  checkTree .module (fun n => match moduleSyntax n with
    | .error _ => false
    | .ok m => m.requests == requests && partitionExports m.imports m.exports == expected) {} (source text)

private def q : ModuleRequest := {specifier := lit "s"}
private def attrs : ModuleRequest :=
  {q with attributes := [⟨lit "a",lit "2"⟩,⟨lit "z",lit "1"⟩]}

-- The same attributed request occurs three times, including one
-- namespace re-export before the corresponding namespace import.
#guard partition
  ("export {x as y,ns as default}; import * as ns from 's' with {z:'1',a:'2'};" ++
   "import {a as x} from 's' with {a:'2',z:'1'}; export * from 's' with {z:'1',a:'2'};")
  [attrs] { indirectEntries := [.indirect attrs (.named (lit "a")) (lit "y"),
    .indirect attrs .namespaceObject moduleDefault], starEntries := [.star attrs] } == some true

#guard partition "export default function f(){} export {f};export * from 's';"
  [q] { localEntries := [.localBinding (lit "f") moduleDefault,.localBinding (lit "f") (lit "f")],
          starEntries := [.star q] } == some true
#guard partition "export default function(){}"
  [] {localEntries := [.localBinding syntheticDefault moduleDefault]} == some true
#guard partition "export * as ns from 's';export * from 's' with {a:'2',z:'1'};"
  [q,attrs] {indirectEntries := [.indirect q .namespaceObject (lit "ns")],
              starEntries := [.star attrs]} == some true

private def backwards := {attrs with attributes := attrs.attributes.reverse}
private def loaded : List LoadedModuleRequest := [⟨backwards,⟨7⟩⟩]

example : Cache loaded :=
  (Cache.empty.complete (req := backwards) (result := .ok ⟨7⟩)
    (failed := []) (next := []) (final := loaded) (by decide) (by decide)).1

example : getImportedModule loaded attrs = some ⟨7⟩ := by decide
example : ModuleLoading.recordCompletion loaded [] attrs (.ok ⟨7⟩) = some (loaded,[]) := by decide
example : ModuleLoading.recordCompletion loaded [] attrs (.ok ⟨8⟩) = none := by decide
example : ModuleLoading.recordCompletion loaded [] attrs (.error .undefined) = none := by decide
example : ModuleLoading.recordCompletion [] [attrs] backwards (.ok ⟨8⟩) = none := by decide

-- An ill-formed list with two equivalent requests witnesses why the
-- cache invariant matters to the single-target lookup.
example : ModuleLoading.target? (loaded ++ [⟨attrs,⟨7⟩⟩]) attrs = some ⟨7⟩ ∧
    getImportedModule (loaded ++ [⟨attrs,⟨7⟩⟩]) attrs = none := by decide

end Checks.ModuleEarlyAudit
