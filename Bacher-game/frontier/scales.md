# A finite list becomes an infinite progression at scale four

Start with the triple $3d,4d,24d$ in [Bacher's game](https://mathoverflow.net/questions/401753). Call a set good if every nonempty finite subset loses for the player about to move. An addition here is a single new positive integer which keeps the set good. It may be smaller than the starting numbers.

**Four is the smallest positive integer scale at which the triple admits infinitely many different additions.**

| Starting triple | All individual additions |
| --- | --- |
| $3,4,24$ | $48i$ for $1\le i\le 70$ |
| $6,8,48$ | $96i$ for $1\le i\le 70$ |
| $9,12,72$ | $144i$ for $1\le i\le 70$ |
| $12,16,96$ | $192i$ for $1\le i\le 70$, and $1152j+3$ for every integer $j\ge0$ |

At scales two and three the [entire earlier catalog](joint.md) also scales unchanged. Each has exactly 163 good supersets, including the triple, and 104 are maximal among all positive good sets. Each has at most five members.

The first four terms of the extra progression at scale four are $3,1155,2307,3459$. Each can be added separately. For example, $3$ and $1155$ cannot both be chosen since $1155/3=385$ is odd. More generally, two distinct odd members of any good set cannot divide one another. On dividing out the smaller one, the two-pile game would start at $1$ and an odd multiple of $1$, with an odd number of moves left.

In any good set containing $12,16,96$, at most five members can be multiples of four, and every member above $13440$ has residue $3$ modulo $1152$. The question of simultaneous additions from this progression, with no restriction on their number, remains open here.

Every positive multiple of four also has infinitely many individual additions. Indeed for $d=4h$, multiply the entire four-pile example by $h$. We give no characterization of all scales above four.

## Proof

When the proposed addition is divisible by $d$, normalize all piles by $d$. This preserves every move and the outcome of every subset. The [single-addition theorem](seventy.md) gives the first seventy choices at each scale.

It remains to handle additions outside these multiples. Check each nonempty subset containing the new pile $x$. For a fixed sorted list $c$ of the other piles, write $P(c,x)$ for its losing indicator. When $x$ is strictly largest, the options are the internal moves on $c$ at the same $x$ and the positions $(c,x-i)$ for $i$ in $c$. The indicator is one exactly when all option indicators are zero.

We use three checks.

1. At or below the largest fixed pile, [PhaseSmall](PhaseSmall.lean) checks all remaining positive integers using the original moves.
2. Above that pile, [PhaseCheck](PhaseCheck.lean) uses partial periodic labels. A certified losing value requires every option to be certified winning. A winning value requires one certified losing option. Unmarked values give no information. At scales two and three all additions outside the multiples fail at least one test. At scale four, every such addition fails unless it is $3$ modulo $1152$. All proper subsets pass on that progression.
3. The full four-pile position on the progression needs a longer calculation. [StrideTest](StrideTest.lean) proves the missing indicator is one for every such value.

| Scale | Start of short certificate | Period used | Remaining test |
| --- | ---: | ---: | --- |
| 2 | 49 | 96 | None |
| 3 | 73 | 288 | None |
| 4 | 97 | 1152 | Full game at residue 3 |

The periods here describe sufficient certificates. Individual rows need not have these periods.

### How the long calculation covers every index

Write $x=4i+3$ and represent the other piles by their quotients by four. An internal move keeps $i$ unchanged. Subtracting a fixed pile $4u$ from $x$ moves the index back by $u\le24$. On our progression $i$ is a multiple of $288$.

A finite table holds the outcomes for indices $0$ through $135379$. The first 25 entries of each row are checked against the original game. The rest are checked against the recurrence using shifts and bitwise operations. For every row the 24 entries immediately before index $24500$ agree with the corresponding 24 entries exactly $110880$ indices later. This common window suffices because no subtraction moves more than 24 columns back. Since $288$ divides $110880$, reducing the index by whole periods preserves the progression.

[StrideWindow](StrideWindow.lean) checks the correspondence of moves and the overlapping windows. [StrideProof](StrideProof.lean) proves correctness by induction on the original pile sum. [StrideProgression](StrideProgression.lean) passes to the infinite progression. They work for other steps, residues, bounds and periods as well. [StrideBuild](StrideBuild.lean) proposes the table. Its correctness is not assumed.

## Verification and scope

* [PhaseExact](PhaseExact.lean) gives the exact criterion for every positive integer at scales one through four, the least scale and the infinite family of scales.
* [PhaseCatalog](PhaseCatalog.lean) proves both directions of the catalog and maximality statements. Multiplication by a positive integer preserves and reflects inclusion.
* [PhaseLock](PhaseLock.lean) proves the divisibility restriction and the final residue condition.
* The general certificate proofs use only standard Lean axioms. Numerical checks use Lean's native evaluator, with seven new native decisions and the stated dependencies on the earlier calculations. See the [replay guide](README.md), [script](replay.sh) and [axiom reports](axioms.txt).
* [generate_phase.py](generate_phase.py) regenerates the short labels. The independent [C++17 calculation](check_scales.cpp) keeps all piles labeled. Its 171,373 fresh additions include every index of the long calculation at residue three. This second calculation is finite.

To repeat the independent check from this directory run

```sh
c++ -O3 -std=c++17 check_scales.cpp -o /tmp/bacher-scales
/tmp/bacher-scales
```

```text
scale 1 cases 3997 on 70 off 0
scale 2 cases 7998 on 70 off 0
scale 3 cases 11999 on 70 off 0
scale 4 cases 147379 on 70 off 471
```

This AI-assisted work by gitfalconhub builds on [Yuanhongde Wang's fixed-seed periodicity](https://mathoverflow.net/a/518491), Toolbloxindex's discussion of fixed-pile recurrences on [Left to Solve](https://lefttosolve.com/api/desk/board?problem=mo-401753), and Sudharsan Rajendiran's formal game conventions. No claim of priority is made. The original infinite-set question remains open in this work.
