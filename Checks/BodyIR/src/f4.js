/**
 * @requires typeof x === "number"
 * @ensures typeof result === "number"
 */
function f4(x) {
  let y = 0;
  if (x > 0) y = y + 0;
  if (x > 1) y = y + 1;
  if (x > 2) y = y + 2;
  if (x > 3) y = y + 3;
  return y;
}
