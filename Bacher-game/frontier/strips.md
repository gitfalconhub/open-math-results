# A test involving only four-heap positions

This is a further consequence of the [two-addition obstruction](progression.md). It isolates a specific pattern one could try to exclude in the original game of [Roland Bacher](https://mathoverflow.net/questions/401753). It is a conditional theorem. The exclusion remains open.

Fix a positive integer $D$. For $k,r>0$ let $B(D,k,r)$ be the losing-position bit of the four heaps

$$
1,\quad 2,\quad 4Dk,\quad 4D\bigl(r+2k(Dk+1)\bigr).
$$

This is an actual legal position. The last heap is in the periodic range from [the row theorem](paired-rows.md). The test uses positive representatives, including $r=2k$ for zero. For $0\le n<k$, say that the row has the pattern of width $n$ when

$$
 B(D,k,2k)=0,\qquad
 B(D,k,r)=r\bmod2,\qquad
 B(D,k,2k-r)=1-(r\bmod2)\quad(1\le r\le n).
$$

For example, the nine bits from $-4$ to $4$ for width four would be `101001010`, with the central bit at zero.

## Theorem

Suppose there is **no** strictly increasing infinite sequence of integers above 2 such that every two of them together with 1 and 2 give a good set. Then there is **one fixed spacing** $D>0$ with the following property.

For every width $n$ there is a step $h>n$ such that **every** $k=1+ht$ with $t>0$ has that pattern of width $n$.

In particular, it suffices to show that for each $D$ some width $n$ has a failure on every candidate progression. The failing index may depend on the progression. A uniform bound on the width for each fixed $D$ would be enough as well. Proving this would settle only the question about two new numbers at once.

## Proof

Use [the progression obstruction](Progression.lean) to obtain $D,M>0$ such that for every $k\equiv1\pmod{2M}$ and $r>0$ we have $B(D,k,r)=1-P(k,r)$, where $P$ is the two-heap losing bit.

Choose $h=2M\, n!\,(n+1)$. For $k=1+ht$ and $1\le r\le n$, $k$ is 1 modulo $2r$. Subtracting $r$ twice preserves the pair outcome, so $P(k,r)=P(1,r)$, which holds just when $r$ is even. The pairs $(k,k-r)$ and $(k,r)$ have the same child, up to order. The pair $(k,2k-r)$ moves to $(k,k-r)$ and hence has the opposite bit to $(k,r)$. Finally $(k,2k)$ moves to the winning tie $(k,k)$ and is losing. Taking complements gives the three displayed requirements.

[AlternatingStrip.lean](AlternatingStrip.lean) formalizes the reflection, both sides of the pattern and the sufficient test directly in terms of the multiset of four heaps. See `arbitrary_strips` and `family_of_strip_breaks` in the namespace `BCert.Row12.Progression` and the [axiom reports](construction-audit.txt).

## Finite checks

Two implementations evaluate a whole period at each $p=1,\ldots,280$. In the notation above $p=Dk$. They sample the last heap at $8p(p+1)+4j$ for $0\le j<2p$. The sample at $j=0$ agrees with the sample a full period later. These checks are separate from the proof.

* [probe_moves.cpp](probe_moves.cpp) enumerates moves on $(1,a,b)$, $(1,1,a,b)$ and $(1,2,a,b)$ in increasing order, retaining two previous rows and the triangle needed for subtraction. It uses no parity formula. Vacant piles are represented by zero. For the row with $a=0$ the three states are $(1,b)$, $(1,1,b)$ and $(1,2,b)$. For $a,b>0$ the options from the last state reduce 2 to 1, reduce one of $a,b$ by 1 or 2, or subtract $a$ from $b$. If one pile equals 1, using it on 2 duplicates the first option.
* [probe_rows.cpp](probe_rows.cpp) uses the paired parity recurrences in [the earlier proof](paired-rows.md), including the boundary triangle and the mixed parity case. The two tables agree on 78,680 bits. The [comparison script](probe_check.py) checks every factorization $p=Dk$ and computes the ordinary pair outcome independently by Euclidean quotients.

For odd $k>1$ the largest width seen was three. For $(D,k)=(9,15)$ and $(23,9)$ the bits from $-4$ to $4$ were `101001011`. The last bit fails width four. These two examples test the pattern, without imposing that the step has the factorial form used in the proof. Isolated exact complements occur too. For example $(6,3)$ gives the complement for all six residues. None of these finite observations proves an asymptotic restriction.

From this directory, use a C++17 compiler and Python 3.9+ with assertions enabled.

```sh
tmp=$(mktemp -d)
c++ -std=c++17 -O3 probe_moves.cpp -o "$tmp/moves"
c++ -std=c++17 -O3 probe_rows.cpp -o "$tmp/rows"
"$tmp/moves" 280 > "$tmp/moves.txt"
"$tmp/rows" 280 > "$tmp/rows.txt"
python3 -B probe_check.py "$tmp/moves.txt" "$tmp/rows.txt"
```

[Recorded output](probe-results.txt) · [Build and credits](new-directions.md)
