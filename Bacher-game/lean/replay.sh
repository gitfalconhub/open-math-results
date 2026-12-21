#!/bin/sh
set -eu

# Run inside a pinned Mathlib project's "lake env".
source_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
cd "$source_dir"

lean --version
for module in BacherDefs BacherTriple BacherThreeSubsets; do
    lean -j1 -DwarningAsError=true -o "$build_dir/$module.olean" "$module.lean"
done
