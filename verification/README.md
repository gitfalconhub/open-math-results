# Verification record

Publication check on 21 December 2026. Each check below ran on the packaged sources. The commands use Python 3.9 or later, C++17, and the Lean dependencies in the linked instructions. Run Python with assertions enabled. Some programs regenerate their own tables, so use a scratch checkout when comparing files.

## Lean

All nine Lean files compiled with Lean 4.33.1, one worker and warnings treated as errors. [Printed axiom dependencies](lean.txt) include only propext, Classical.choice and Quot.sound. One file contains only definitions. The audit applies to the declarations named in the log. The changes to the definition file for distribution concern its attribution and scope comment only.

- [Erdős import and four files](../Erdos-647/README.md)
- [Bacher definitions and triple proof](../Bacher-game/lean/README.md)
- [Bacher scaling and residue arithmetic](../Bacher-game/seven-obstruction/README.md)

## Independent computations

From the repository root, the following commands replay the checks selected for publication.

```sh
python3 -B Ordered-partitions/derivative_cert.py
python3 -B Ordered-partitions/extend_derivative.py
python3 -B Ordered-partitions/normalized_rank.py
python3 -B Ordered-partitions/check_linear_examples.py
python3 -B Ordered-partitions/prefix_hall.py 500 10 90
python3 -B Bacher-game/check_examples.py
python3 -B Bacher-game/seven-obstruction/check_halves.py
python3 -B Erdos-647/check_interval.py
python3 -B Erdos-647/verify_interval.py
python3 -B Erdos-647/second-investigation/search/verify.py
python3 -B Erdos-647/methods/verify_power_obstructions.py
python3 -B Erdos-647/second-investigation/square-offsets/certify.py
python3 -B Erdos-647/high-window/check.py
python3 -B Erdos-647/check_square_offsets.py
```

The [C++17 verifier](../Bacher-game/seven-obstruction/README.md) was also rebuilt with assertions and validation enabled. Its output matched the [recorded run](../Bacher-game/seven-obstruction/verification.txt). The smaller Python checker reproduced the [four halving decisions](../Bacher-game/seven-obstruction/halves.txt). The seven-pile program generalizes the earlier six-set check. It does not decide whether an infinite example exists.

The archive also includes earlier searches and their replay instructions. The two-billion-term progression was checked here from its saved certificates. The original generation, earlier game censuses and other exploratory calculations were not all rerun for this release. The asymptotic estimates remain written arguments.
