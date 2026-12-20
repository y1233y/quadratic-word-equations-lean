#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
export LAKE_JOBS=1
export PYTHONUTF8=1
export PYTHONOPTIMIZE=0
lean_exe="${QWE_LEAN:-lean}"
lake env "$lean_exe" --version
lake build Qwe
for src in Results.lean StatementAudit.lean Audit.lean AuditPieces.lean AuditPaper.lean AuditRoutes.lean; do
  echo "Checking $src"
  lake env "$lean_exe" "$src"
done
python3 tools/check_routes.py
python3 tools/check_appendix.py
echo 'Verification completed.'
