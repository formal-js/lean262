#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
tools/fetch_spec.sh
python3 tools/grammar.py --check
python3 tools/grammar_summary.py --check
python3 tools/intrinsics.py
python3 tools/case_mapping.py --check
python3 tools/normalization.py --check
python3 tools/regexp_casefold.py --check
python3 tools/regexp_properties.py --check
python3 tools/inventory.py --check
python3 -m unittest tools.test_test262_syntax tools.test_test262_runtime tools.test_test262_pool
lake build
tools/body_ir.sh --check
lake env lean tools/Audit.lean
lake env lean -s 65536 --run tools/RunRealm.lean
if [[ "${1:-}" == --compare ]]; then
  lake build ecma-run
  python3 tools/test_series.py .lake/build/bin/ecma-run
  python3 tools/test_realm_series.py .lake/build/bin/ecma-run
  python3 tools/test_async_series.py .lake/build/bin/ecma-run
  python3 tools/test_module_series.py .lake/build/bin/ecma-run
  python3 tools/test_scheduled_series.py .lake/build/bin/ecma-run
  python3 tools/test_web_targets.py .lake/build/bin/ecma-run
  python3 tools/test_syntax_asi.py .lake/build/bin/ecma-run
  node tools/vectors.mjs | lake env lean --run tools/Compare.lean
  node tools/format_vectors.mjs | lake env lean --run tools/CompareFormat.lean
  node tools/json_vectors.mjs | lake env lean -s 65536 --run tools/RunRealm.lean --compare
  lake env lean -s 65536 --run tools/RunRealm.lean --iterator-examples
  node tools/script_vectors.mjs | lake env lean -s 65536 --run tools/RunRealm.lean --compare-scripts
  lake env lean -s 65536 --run tools/RunRealm.lean --check-source '2' '(a,);' '/(/;' 'export const x=1;'
  lake env lean -s 65536 --run tools/RunRealm.lean --module-examples
  node --experimental-vm-modules tools/module_vectors.mjs | lake env lean -s 65536 --run tools/RunRealm.lean --compare-modules
  python3 tools/normalization.py --test
fi
