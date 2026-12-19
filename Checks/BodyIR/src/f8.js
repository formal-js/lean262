/**
 * @requires typeof x === "number"
 * @ensures typeof result === "number"
 */
function f8(x) {
  let y = 0;
  if (x > 0) y = y + 0;
  if (x > 1) y = y + 1;
  if (x > 2) y = y + 2;
  if (x > 3) y = y + 3;
  if (x > 4) y = y + 4;
  if (x > 5) y = y + 5;
  if (x > 6) y = y + 6;
  if (x > 7) y = y + 7;
  return y;
}
