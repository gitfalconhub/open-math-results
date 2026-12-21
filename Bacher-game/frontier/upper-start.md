# The smallest larger start is 73

Take distinct odd positive starts $p<q$, and require every nonempty subset of $\{p,2p,q,2q\}$ to be P in [Bacher’s game](https://mathoverflow.net/questions/401753). The smallest possible value of $q$ is **73**, attained only with $p=19$.

The two sharp minima use different witnesses.

| Objective | Smallest value | Verified set |
|---|---:|---|
| Minimize $p$ | 17 | 17, 34, 79, 158 |
| Minimize $q$ | 73 | 19, 38, 73, 146 |

[The lower-start proof](least-start.md) already gives $p\ge17$ even when $q$ is unrestricted. It remains to inspect $17\le p<q\le73$ with both odd. Among the 406 pairs in that triangle, all but $(19,73)$ have a pair or triple with a winning move to an already verified P position. [The witness proof](sharp-double.md) checks all 15 nonempty subsets of the remaining set.

[UpperReduction.lean](UpperReduction.lean) proves the reduction and [LeastUpper.lean](LeastUpper.lean) supplies the 405 exclusions. The theorems `BCert.UpperStart.unique` and `BCert.UpperStart.least_upper_start` use only standard Lean axioms. The finite strategy generator uses the same local checker and anchored shortcuts as the lower-start proof.

To regenerate the proof in this directory, use C++17 and Python 3.9 or later.

```sh
build=$(mktemp -d)
c++ -std=c++17 -O2 upper_search.cpp -o "$build/upper-search"
"$build/upper-search" > "$build/positions.txt"
python3 -B make_upper.py < "$build/positions.txt" > "$build/LeastUpper.lean"
cmp LeastUpper.lean "$build/LeastUpper.lean"
```
