#!/bin/sh
# Run with lake env sh /absolute/path/to/chain-window/replay.sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
cd "$here"
for m in WordMoves VerifyBook Table TableProof UniqueExtension Rows AllSeeds ChainWindow
do
    case "$m" in
        ChainWindow) src="$m.lean" ;;
        *) src="../next/$m.lean" ;;
    esac
    lean -j1 -DwarningAsError=true -o "$build/$m.olean" "$src"
done
