# The five-pile test

Fix an exponent $e\ge0$. Take an even $x$ sufficiently large for that exponent, any positive $d$ and any positive $c\le x^e$. Consider

$$
S=\{d,dx,2dx,4dx,8cdx\}.
$$

**Every one of the 30 nonempty proper subsets is P.** Consequently the only question left in testing the goodness of this set is the full five-pile game. [FiveChain](FiveChain.lean) proves the result as `fivePower` using only the standard axioms. The argument also works with the [explicit ratio-four bounds](even-chains.md) via `fiveProper`.

## Why only one test is left

It suffices to cover the five possible deletions, because every proper subset misses at least one element. Four deletions give the earlier [Ho2ru family, note 2625693](https://lefttosolve.com/api/desk/board?problem=mo-401753), $\{b,by,2by,4rby\}$ with even $y>0$. The fifth is precisely the [ratio-four theorem](every-power.md).

| Element deleted | Parameters for the remaining good set |
| --- | --- |
| $d$ | $b=dx,\ y=2,\ r=c$ |
| $dx$ | $b=d,\ y=2x,\ r=c$ |
| $2dx$ | The ratio-four set $\{d,dx,4dx,8cdx\}$ |
| $4dx$ | $b=d,\ y=x,\ r=2c$ |
| $8cdx$ | $b=d,\ y=x,\ r=1$ |

## Why the last test cannot be dropped

Set $c=d=1$. The first three positive even scales 2, 4 and 6 give good five-element sets. At scale 8 all proper subsets still pass. However, the full game permits the winning opening

$$
(1,8,16,32,64)\longrightarrow (1,8,16,32,48)
$$

by subtracting 16 from 64. The destination is P. The failure and the goodness of the proper subsets persist under every positive common scaling. This illustrates why scaling $\{1,2,4,8\}$ and adjoining 1 needs an extra test even on an even-quotient chain.

This example concerns a particular small scale. It says nothing about eventual success or failure at all sufficiently large scales. Bacher’s [original question](https://mathoverflow.net/questions/401753) also gives a different failing subset of powers of two containing 64. No priority is claimed for the example.

## Verification

* [FirstFive](FirstFive.lean) proves the three successes, the P destination, the legal move and the scaled failure. The proper-subsets conclusion at scale 8 has a separate proof using only the standard axioms.
* [ReplyTable](ReplyTable.lean) proves that a finite collection of positive positions is sound if every move out of a member admits a reply back into the collection. Two moves strictly decrease the sum. This proof is independent of how a collection is generated.
* One compiler-backed decision checks this finite collection and membership of the required positions. See [the five-pile axiom reports](five-axioms.txt). The finite data are generated locally inside Lean. No external file is needed for this decision.
* [An independent Python check](five_check.py) uses the literal game on sorted multisets and tests all four scales, including the legal winning moves from each full set. [Expected output](five_check.txt).

See the [replay instructions and credits](even-chains.md#verification-and-credit).
