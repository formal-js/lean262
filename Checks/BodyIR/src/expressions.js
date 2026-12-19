// Expression-heavy returns.
function both(a, b) {
  return a > 0 && b > 0 ? 1 : 0;
}

function score(a, b, c) {
  return a > 0 && b > 0 ? (a * b + c) % 7 - (a - b) / 2 : -(a + b * c) <= 3 || c === 0;
}
