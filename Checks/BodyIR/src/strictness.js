// Constructs whose lowering depends on the strictness of the code.
function withScope(o) {
  with (o) return x;
}

function deleteName(x) {
  return delete x;
}

function assignNames() {
  eval = 1;
  arguments = 2;
  return eval;
}

function blockFunctions(x) {
  if (x) {
    function g() { return 1; }
  }
  return typeof g;
}

function legacyOctal() {
  return 010;
}

function directive(x) {
  "use strict";
  return x + 1;
}

function catchName(f) {
  try {
    return f();
  } catch (e) {
    var e = 1;
    return e;
  }
}

function nested(xs) {
  const strictInner = function () { "use strict"; return this; };
  return xs.map((x) => x * 2).concat([strictInner]);
}
