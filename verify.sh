#!/bin/sh
# Use Lean 4.28.0 from PATH or specify the absolute path via LEAN_BIN.
set -eu
cd "$(dirname "$0")"
bin="${LEAN_BIN:-lean}"
"$bin" --version
base=$(pwd)
build=$(mktemp -d "$base/.lean-check.XXXXXXXX")
export LEAN_PATH="$build"
for m in Circles Odd Infinite First Boundary Density CheckTable
do
  echo "=== $m.lean ==="
  "$bin" -j 2 -s 65536 -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
done
echo "=== Rows.lean ==="
"$bin" -j 2 -s 65536 -DwarningAsError=true --run Rows.lean > "$build/first-values.txt"
test "$(wc -l < "$build/first-values.txt")" -eq 1201
echo '1201 first indices computed'
echo 'PASS'
