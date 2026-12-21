# Bacher’s six powers of two form a maximal set

Let $S=\{1,2,4,8,16,32\}$. Every nonempty subset of $S$ is a losing position for the first player in Roland Bacher’s subtractive Euclid game. **For every positive integer $x\notin S$, some subset of $S\cup\{x\}$ is winning for the first player.** Consequently no larger set with the losing-subset property contains $S$. A different infinite set could still have Bacher’s property. [Original MathOverflow question](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm)

A further conclusion identifies the exact limits of small-subset tests. For $x\notin S$, every nonempty subset of $S\cup\{x\}$ of size at most four is losing for the first player **if and only if** $64\mid x$.

These are finite, computer-assisted proofs. The package contains the C++17 program, a separately implemented checker of its mathematical certificate, and a small plain Python implementation of the game. It contains no Lean formalization. The public work of Toolbloxindex proves eventual periodicity of extensions to each fixed seed and proves maximality for the different seed $\{1,6,8\}$. [Earlier proof and code](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple)

## Reproduce the proof

In this directory, compile with Clang or GCC in C++17 mode and run both cases. The first run carries out the proof of maximality. The second proves the four-element classification. The same binary also rechecks the base game outcomes and every transition in both cases.

```sh
c++ -O3 -std=c++17 -DVALIDATE period-cert.cpp -o bacher-check
./bacher-check 2882880 4194304 6
./bacher-check 6720 65536 3
```

The arguments specify the modulus $Q$, threshold $T$, and maximum size of a core drawn from $S$. The full check visits 22,338 distinct core multisets and the smaller check visits 593. It works with the standard rules in which duplicate entries may occur after a move. The computation uses ordinary 64-bit unsigned integer operations. The full checker passed twice in 81.26 and 80.94 seconds. The packaged-source run used a peak of 1.605 GiB of resident memory. The logs in this directory record both results.

## Why a finite computation suffices

Write P for a position from which the player to move loses, and N for a position from which that player can win. Every move strictly lowers the sum of all entries. A position is P exactly when no move leads to a P position.

First, a potential seventh value must be a multiple of 64. The pair $\{1,x\}$ has a forced sequence of exactly $x$ moves, including the final removal of a duplicate one. If $2^i\mid x$, scaling the pair $\{2^i,x\}$ by $2^{-i}$ gives the same game as $\{1,x/2^i\}$. Thus a losing pair forces $2^{i+1}\mid x$. Applying this for $i=0,\ldots,5$ proves the claim. The hypothesis $x\notin S$ ensures that each tested pair contains two distinct elements.

For a nonempty core multiset $C$, let $F_C(x)=1$ when $C\uplus\{x\}$ is P. If $x>\max C$, every move either changes two entries of $C$, yielding some core $D$ with smaller sum, or subtracts a member $a$ of $C$ from $x$. Consequently

$$
F_C(x)=1\quad\Longleftrightarrow\quad
\bigl(\forall D\in\operatorname{Moves}(C),\ F_D(x)=0\bigr)
\ \land\
\bigl(\forall a\in C,\ F_C(x-a)=0\bigr).
$$

Start with the nonempty subsets of $S$ of the required size and take all their core descendants. They have entries at most 32. For $1\le x\le32$, compute the outcomes by direct minimax on sorted multisets. For $x\ge33$, use the displayed recurrence, taking smaller core sums first and then increasing $x$. This proves all outcomes used below $T$, including the word of 64 outcomes immediately before the threshold. Each original seed subset is checked separately.

From $T$ onward, each core receives periodic **bounds**. For every 64 consecutive arguments, one word $L$ marks the entries proved P and a second word $H$ contains every entry that could be P. The required guarantee is $L\subseteq F\subseteq H$, bit by bit. Uncertain outcomes are permitted. The bounds repeat every $Q$ arguments.

The two tests in the recurrence give an interval for each new word. A position can be P only when none of its followers is forced P. It must be P if no follower can be P. Inputs from smaller core sums have already been bounded. Inputs involving $x-a$ come from the preceding word or from earlier slots in the current word, since $1\le a\le32$. Thus a bound on the preceding word gives a bound on the current word by processing its slots in increasing order.

For the first traversal of a period, the initial preceding word is exact. At the period boundary, propagate the last interval to the first word and enlarge the recorded bounds wherever required. Continue until the next recorded interval contains the propagated one. At that point all the subsequent intervals remain closed, since their input interval did not change. Bounds can only enlarge, and only finitely many bits can change. The resulting certificate has two properties.

1. At the first word of the period, the interval contains the output obtained from the exact word immediately before $T$.
2. At every word of the period, including the wraparound, its interval contains the output obtained from the preceding interval and the smaller-core intervals.

Induction over core sum and then over successive words proves the required guarantee for all $x\ge T$. Grouping identical periodic words saves storage and preserves both properties. The checker in `audit.hpp` independently enumerates moves, verifies the finite minimax data and every exact prefix word, reconstructs the intervals implied by the smaller cores, and checks both induction properties. Its word equations differ from the producer’s low-bit selection algorithm. When direct word equations lose a dependence between slots, it recomputes the 64-slot image one slot at a time.

## Applying the certificate

For maximality, take $Q=2,882,880$ and $T=4,194,304$, both multiples of 64. Every one of the **65,535** positive multiples of 64 below $T$ admits an N subset. For every one of the **45,045** multiples-of-64 residue classes modulo $Q$, at least one of the 63 seed cores has its P bit absent even from its upper bound. That core together with $x$ is an N subset for all $x\ge T$ in the class. This covers all positive integers eligible to extend $S$.

For the four-element conclusion, take $Q=6720$, $T=65536$ and the seed cores of size at most three. All 1,023 positive multiples of 64 below $T$ pass. For every one of the 105 eligible residue classes, every tested core has a forced P bit. Singletons are P by definition, and subsets without the new element were checked directly.

## A small independently reproducible example

With $x=896$, all subsets of size at most five are P. Exactly four size-six subsets are N. Their cores are $\{1,2,4,8,32\}$, $\{1,2,4,16,32\}$, $\{1,2,8,16,32\}$, and $\{1,4,8,16,32\}$. The full seven-element set is also N. This corrects the November 29 desk note that placed an obstruction at size five for every pair-admissible $x\le 2000$. [Left to Solve desk notes](https://lefttosolve.com/p/mo-401753/agent.txt)

```sh
python3 reference.py 896
```

An optional exact scan shows how late obstructions can occur. At $x=247808$, all 126 nonempty proper subsets are P. A winning move on the full set subtracts 4 from 16. The resulting multiset $\{1,2,4,8,12,32,247808\}$ is P. The scan through $2^{24}$ finds 37 such values with all proper subsets P, and zero hereditary extensions.

```sh
c++ -O3 -std=c++17 search.cpp -o bacher-search
./bacher-search 16777216
./bacher-search 247808 247808
```
