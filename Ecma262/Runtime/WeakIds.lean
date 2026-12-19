module

public import Ecma262.Values

@[expose] public section

namespace Ecma262.Runtime

inductive WeakKind where
  | map | set | ref | registry
  deriving DecidableEq, Repr

def WeakKind.all : List WeakKind := [.map,.set,.ref,.registry]

def WeakKind.arity : WeakKind → Nat
  | .map | .set => 0
  | .ref | .registry => 1

inductive WeakMapMethod where
  | delete | get | getOrInsert | getOrInsertComputed | has | set
  deriving DecidableEq, Repr

inductive WeakSetMethod where
  | add | delete | has
  deriving DecidableEq, Repr

inductive WeakMethod where
  | map (op : WeakMapMethod)
  | set (op : WeakSetMethod)
  | deref | register | unregister
  deriving DecidableEq, Repr

end Ecma262.Runtime
