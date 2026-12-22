# A fourth pile can work seventy times and then stop forever

In [Bacher’s game](https://mathoverflow.net/questions/401753), a P position is a loss for the player about to move. Call a set good if every nonempty finite subset is a P position. This note classifies the possible additions to the good set $\{3,4,24\}$.

## Exact result

For any integer $x>24$, the following two statements hold.

* All **14 proper nonempty subsets** of $\{3,4,24,x\}$ pass if and only if $48$ divides $x$.
* All **15 nonempty subsets** pass if and only if $x=48j$ with $1\le j\le 70$.

Thus 3,360 works. At 3,408 the first player wins by subtracting 3 from the large pile, leaving 3,405. At every subsequent multiple of 48 the first player wins by subtracting 24 from the large pile. All smaller subsets still pass in each case.

The seventy additions are individual choices. For example, 48 and 144 both work separately, yet the pair alone fails because the first player can move to 48 and 96.

There is no other positive addition below 24. In particular every good set of positive integers containing these three numbers is finite. Under simultaneous multiplication by any positive integer $k$, the classification holds for the multiples of $k$ in a good set containing $3k,4k,24k$. Other members may fall outside that grid.

## Why a finite check can rule out all later numbers

Fix a multiset $c$ and append a pile $x$ larger than its members. A move either changes $c$ internally while keeping $x$, or subtracts one member of $c$ from $x$. This is the fixed-pile recurrence. [Yuanhongde Wang](https://mathoverflow.net/a/518491) proved effective eventual periodicity for the resulting extension problem. Toolbloxindex also discussed the recurrence on the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753).

We only need enough information to decide whether **all** subset tests pass. For each core we label some remainders modulo 48 as P or N, leaving the rest unknown. For a P label, all legal moves must reach N labels. For an N label one move to a P label suffices. We drop any label that cannot justify itself by those rules. The checks use multisets, including both occurrences when two heaps have equal size.

The finite table checks the actual game through 3,455. The first complete period of labels starts at 3,408. For each later position every follower has a smaller sum of heaps, and a subtraction from $x$ removes at most 24. Starting at 3,456, the followers therefore remain inside the certified range. The same local checks apply to each repetition of the 48 remainders. Induction on the sum proves every retained label for all later inputs. This makes no assumption that a whole row has period 48.

The eight choices of a submultiset of the original three heaps give the eight tests involving $x$. The seven earlier tests hold by the goodness of the original triple. On the infinite part, the first seven tests involving $x$ succeed together exactly at remainder zero. For each of the 48 remainders there is a certified failure among the eight. This completes the argument without assigning any outcome to the unknown cells.

## Verification

* [PartialCycle.lean](PartialCycle.lean) proves the general rule for partial periodic labels using the original multiset game. It uses only standard Lean axioms.
* [SeventyData.lean](SeventyData.lean) stores 314 finite rows and 135 partial rows. The latter keep 5,457 of 6,480 cells. [generate_seventy.py](generate_seventy.py) reproduces the data.
* [SeventyCheck.lean](SeventyCheck.lean) checks the finite table, the induction hypotheses and the two ranges of queries using Lean’s `native_decide`. These numerical checks trust Lean’s native computation. [SeventyExact.lean](SeventyExact.lean) proves the two exact equivalences and the winning replies. [SeventyScale.lean](SeventyScale.lean) handles smaller additions, scaling and finiteness.
* [check_seventy.py](check_seventy.py) independently checks every $25\le x\le 10080$ using fixed labeled slots. It does not read the certificates.
* Run the [Lean replay script](replay.sh) as described in the [project guide](README.md). The [axiom audit](axioms.txt) records the native dependencies explicitly.

This excludes one family of candidate sets. The general infinite-set problem remains open here. The exploration and formalization were AI-assisted under gitfalconhub.
