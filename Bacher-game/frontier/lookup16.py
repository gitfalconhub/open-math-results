"""Read the certified Bacher extension table, in actual pile units."""
import argparse
import json
from pathlib import Path


def load_table():
    data = Path(__file__).with_name("patterns.txt").read_text(encoding="utf-8")
    return {tuple(v["seed"]): v for v in map(json.loads, data.splitlines())}


def accepts(record, value):
    if value < 1 or value in record["seed"]:
        return False
    if value < record["start"]:
        return value in record["early"]
    return value % record["period"] in record["residues"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("seed", nargs="*", type=int, help="starting pile sizes")
    p.add_argument("--scale", type=int, default=1, help="common divisor of every input")
    p.add_argument("--add", type=int, nargs="+", default=[], help="test each addition separately")
    args = p.parse_args()
    d = args.scale
    if d <= 0 or any(n <= 0 for n in args.seed + args.add):
        p.error("Use positive integers.")
    if len(set(args.seed)) != len(args.seed):
        p.error("Use distinct starting numbers.")
    if any(n % d for n in args.seed + args.add):
        p.error("Every input must be divisible by the scale. Other residues are outside this test.")
    seed = tuple(sorted(n//d for n in args.seed))
    if any(n > 16 for n in seed):
        p.error("The starting numbers divided by the scale must be at most 16.")
    row = load_table().get(seed)
    if row is None:
        print("This starting set already fails. No addition can repair it.")
        return
    print("Good starting set.")
    if d != 1:
        print(f"Only multiples of {d} are being considered.")
    if not row["residues"]:
        print("All possible additions", [d*x for x in row["early"]])
    else:
        print("Infinitely many individual choices.")
        print("Threshold", d*row["start"], "period", d*row["period"], "in pile units")
        if not args.add:
            print("Choices below the threshold", [d*x for x in row["early"]])
            print("Residues from the threshold", [d*x for x in row["residues"]])
    for n in args.add:
        if n//d in seed:
            result = "already present"
        else:
            result = "works" if accepts(row, n//d) else "fails"
        print(n, result)


if __name__ == "__main__":
    main()
