// Statements and expressions of each kind whose lowering is data.
function loops(n) {
  let total = 0;
  for (let i = 0; i < n; i++) {
    if (i % 2 === 0) continue;
    total += i;
  }
  let k = n;
  while (k > 0) {
    k = k - 1;
    if (k === 3) break;
  }
  do {
    k++;
  } while (k < 2);
  outer: for (var j = 0; j < 3; j = j + 1) {
    for (;;) {
      break outer;
    }
  }
  return total + k;
}

function iterate(xs) {
  let sum = 0;
  for (const x of xs) sum += x;
  for (const key in xs) sum += 1;
  return sum;
}

function classify(x) {
  switch (typeof x) {
    case "number":
      return x > 0 ? "positive" : "other";
    case "string":
      return `text ${x} of length ${x.length}`;
    default:
      return "other";
  }
}

function safeDivide(a, b) {
  try {
    if (b === 0) throw new RangeError("division by zero");
    return a / b;
  } catch (e) {
    return 0;
  } finally {
    a = 0;
  }
}

function compose(f, g) {
  const h = (x) => f(g(x));
  function twice(y) {
    return h(h(y));
  }
  const same = function inner(z) {
    return z;
  };
  return same(twice);
}

function matches(s) {
  return /^[a-z]+$/u.test(s) && s.length > 0;
}

function tagged(tag, x) {
  return tag`value ${x}`;
}
