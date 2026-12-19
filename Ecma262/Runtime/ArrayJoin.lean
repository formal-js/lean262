module

public import Ecma262.Runtime.ArrayJoin.Abrupt

@[expose] public section

/-!
Array.prototype.join, Array.prototype.toLocaleString and
Array.prototype.toString.

* ArrayJoin.public_join, public_locale and public_display reduce
  calls through installed properties to heap-sensitive operations.
* ArrayJoin.normal and abrupt characterize JoinIndexedProperties by
  its sequence of visits and exact bounded UTF-16 concatenations.
* ArrayJoin.boundary and non_string exhibit concrete generic receivers
  under the installed methods.
-/
