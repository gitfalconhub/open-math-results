"""Replay the exact finite search, six-pile move, and periodic necessary condition."""
import os
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
FINITE = ROOT.parent / "rows.cpp"
X = 2_239_232
SEED = [1, 2, 4, 8, 32, 80]


def checked(*args):
    return subprocess.run([str(arg) for arg in args], text=True, check=True, capture_output=True)


def compile_cpp(source, binary, *flags):
    checked(os.environ.get("CXX", "c++"), "-std=c++17", "-O3", *flags, source, "-o", binary)


def main():
    started = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        finite = path / "finite"
        compile_cpp(FINITE, finite)
        search = checked(finite, X, 4, *SEED)
        assert search.stdout.splitlines() == [str(X)], search.stdout
        assert search.stderr.splitlines() == ["2 34987", "3 20993", "4 6344", "5 1"], search.stderr
        print(f"Only candidate through size five in [1, {X:,}] is {X:,}.", flush=True)

        move = path / "move"
        compile_cpp(ROOT / "winning-move.cpp", move)
        winner = checked(move)
        assert winner.stdout.splitlines() == ["Original outcome N", "P option: 1 2 4 8 32 2239200"]
        print(winner.stdout.strip(), flush=True)

        cert = path / "cert"
        compile_cpp(ROOT / "cert.cpp", cert, "-DVALIDATE")
        residues = path / "residues.txt"
        result = checked(cert, 40320, 65536, 4, residues)
        summary = result.stdout + result.stderr
        assert "early 0 possible 84 forced 0" in summary, summary
        allowed = {int(line) for line in residues.read_text().splitlines()}
        reference = {int(line) for line in (ROOT / "check40320.res").read_text().splitlines()}
        assert len(allowed) == 84 and allowed == reference and X % 40320 in allowed
        assert all(r % 320 == 192 and 0 <= r < 40320 for r in allowed)
        print("Verified 84 necessary residue classes modulo 40,320.", flush=True)
    print(f"All checks passed in {time.monotonic() - started:.2f} seconds.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization so that certificate assertions execute.")
    main()
