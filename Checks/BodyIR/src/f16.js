/**
 * @requires typeof x === "number"
 * @ensures typeof result === "number"
 */
function f16(x) {
  let y = 0;
  if (x > 0) y = y + 0;
  if (x > 1) y = y + 1;
  if (x > 2) y = y + 2;
  if (x > 3) y = y + 3;
  if (x > 4) y = y + 4;
  if (x > 5) y = y + 5;
  if (x > 6) y = y + 6;
  if (x > 7) y = y + 7;
  if (x > 8) y = y + 8;
  if (x > 9) y = y + 9;
  if (x > 10) y = y + 10;
  if (x > 11) y = y + 11;
  if (x > 12) y = y + 12;
  if (x > 13) y = y + 13;
  if (x > 14) y = y + 14;
  if (x > 15) y = y + 15;
  return y;
}
