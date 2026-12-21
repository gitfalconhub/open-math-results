#!/bin/sh
# Run with lake env sh /absolute/path/to/next/replay.sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
cd "$here"
for m in WordMoves VerifyBook Table TableProof UniqueExtension PairWindow TwoUnits Gate Scaling BacherDefs BacherTriple Consecutive Rows AllSeeds ScaleBlock Doubles
do
    case "$m" in
        Scaling) src="../seven-obstruction/$m.lean" ;;
        BacherDefs|BacherTriple) src="../lean/$m.lean" ;;
        *) src="$m.lean" ;;
    esac
    lean -j1 -DwarningAsError=true -o "$build/$m.olean" "$src"
done
