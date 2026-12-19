#!/usr/bin/env bash
# Regenerate the kernel checks of the data lowering in Checks/BodyIR from the
# JavaScript sources in Checks/BodyIR/src. With --check, compare instead.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
mode=${1:-}
emit() {
  local out=$1
  shift
  if [[ $mode == --check ]]; then
    lake env lean --run tools/IRCheck.lean "$@" | diff -u "$out" -
  else
    lake env lean --run tools/IRCheck.lean "$@" > "$out"
  fi
}
src=Checks/BodyIR/src
emit Checks/BodyIR/VcScaling.lean VcScaling $src/f4.js $src/f8.js $src/f16.js
emit Checks/BodyIR/Showcase.lean Showcase $src/showcase.js $src/expressions.js
# The jsv examples are strict module code, whose functions have the module goal.
emit Checks/BodyIR/ShowcaseStrict.lean ShowcaseStrict --strict --module $src/showcase.js
emit Checks/BodyIR/Constructs.lean Constructs $src/constructs.js
emit Checks/BodyIR/Data.lean Data $src/data.js
# Sloppy code whose lowering depends on the strictness.
emit Checks/BodyIR/Strictness.lean Strictness $src/strictness.js
emit Checks/BodyIR/DataStrict.lean DataStrict --strict --module $src/data.js
