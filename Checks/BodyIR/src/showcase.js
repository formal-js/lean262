// The jsv demo and showcase functions, with their TypeScript types erased.
function orderTotal(price, quantity, coupon, isMember) {
  const subtotal = price * quantity;
  let discount = 0;
  if (coupon === "SAVE20" && subtotal >= 20) discount = discount + 20;
  if (isMember && subtotal >= 10) discount = discount + 10;
  return subtotal - discount;
}

function resolveTimeout(requested, env) {
  const fallback = env === "dev" ? 120000 : 30000;
  return requested || fallback;
}

function canAccess(action, role, state, viaShareLink) {
  if (state === "archived") return action === "view";
  if (role === "admin") return true;

  // Anyone with a share link can read the post.
  if (viaShareLink) return action === "view";

  if (state === "draft") return role === "owner";
  if (action === "view") return true;
  return role === "owner";
}

function lateFeeAfter(owed, daysLate, isFirstOffense) {
  const fee = daysLate > 30 ? 25 : daysLate > 3 && !isFirstOffense ? 5 : 0;
  return fee > owed ? owed : fee;
}

function lateFeeBefore(owed, daysLate, isFirstOffense) {
  let fee = 0;
  if (daysLate > 3) fee = 5;
  if (daysLate > 30) fee = 25;
  if (isFirstOffense && daysLate <= 30) fee = 0; // first offenses get a pass
  if (fee > owed) fee = owed;
  return fee;
}

function lateFeeTweaked(owed, daysLate, isFirstOffense) {
  const fee = daysLate > 30 ? 25 : daysLate >= 3 && !isFirstOffense ? 5 : 0;
  return fee > owed ? owed : fee;
}

function shippingFee(subtotal, isMember, coupon) {
  let total = subtotal;
  if (coupon === "SAVE5" && total >= 20) total = total - 5; // $5 off orders from $20
  if (isMember) total = total - 2; // members save $2

  if (total >= 50) return 0;
  return isMember ? 4 : 7;
}
