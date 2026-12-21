#!/bin/sh
# Run with lake env sh /absolute/path/to/triple36/replay.sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
cd "$here"
for m in WordMoves VerifyBook Table TableProof UniqueExtension Rows AllSeeds SixBits SixSmall SixRows SixPeriod SixQuery SixExact
do
    case "$m" in
        Six*) src="$m.lean" ;;
        *) src="../next/$m.lean" ;;
    esac
    lean -j1 -DwarningAsError=true -o "$build/$m.olean" "$src"
done
