#!/bin/sh
# Run with lake env sh /absolute/path/to/frontier/replay.sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
cd "$here"
for m in WordMoves VerifyBook Table TableProof UniqueExtension Rows AllSeeds PairWindow Doubles Scaling EvenRatio RatioBound RatioUnits RatioPass RatioInfinite RatioProgression RatioSequence RatioPrime DiagonalCRT OddRatio TwoRow BacherDefs BacherTriple Consecutive ScaleBlock Rigidity Reflect FourData FourCheck FourQuery FourPrime Strategy SharpDouble FourExact DoublePeriod Adjacency FullPeriod
do
    case "$m" in
        Scaling) src="../seven-obstruction/$m.lean" ;;
        BacherDefs|BacherTriple) src="../lean/$m.lean" ;;
        WordMoves|VerifyBook|Table|TableProof|UniqueExtension|Rows|AllSeeds|PairWindow|Doubles|Consecutive|ScaleBlock) src="../next/$m.lean" ;;
        *) src="$m.lean" ;;
    esac
    lean -j1 -DwarningAsError=true -o "$build/$m.olean" "$src"
done
