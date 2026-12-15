#!/bin/sh
set -eu
cd "$(dirname "$0")"
LOCKDIR="/tmp/math-sprint-lean-build.lock"
while ! mkdir "$LOCKDIR" 2>/dev/null; do sleep 5; done
trap 'rmdir "$LOCKDIR" 2>/dev/null || true' EXIT
lake build
rmdir "$LOCKDIR"
trap - EXIT
lake env lean Audit.lean
