# Two changes that must stay in place

In [Roland Bacher's game](https://mathoverflow.net/questions/401753)
let $P(a,x)$ say that $1,2,a,x$ is a loss for the player to move.
Put

$$
 W_t(r)=P(4k,4(2kt+r)),\qquad q=\lfloor k/3\rfloor,\qquad
 u=W_{q-1},\quad v=W_q,\quad F=W_{q+1}.
$$

The ordinary sites are $1\le r<k$. Count changes between consecutive
sites, without closing the word into a circle. A **retained edge**
has the same ordered unequal pair at every reading $t\ge q-1$.

Write $\mathcal F$ for the existence of a strictly increasing infinite
sequence of integers above two such that adjoining any two of them
to 1 and 2 gives a set whose fifteen nonempty subsets are losing.
Bacher's full question requires all nonempty finite subsets.

## A test on one earlier reading

If $\mathcal F$ fails, there must be arbitrarily large primes
$p\equiv 11\pmod {12}$ for which $k=p$ has the following property.
At one of the three pairs of centers

$$
   (22,30),\qquad (26,30),\qquad (26,34)
$$

**both** centers have the triple $010$ in $u$. At a center $r$ the
three sites are $r-1,r,r+1$. The same two triples persist at every
$t\ge q-1$. At one of their centers $r\in\{26,30\}$ the edge $10$
at $r,r+1$ was **absent at the first reading** $W_1$.

There is a fixed $d>0$ so that, for arbitrarily large such $p$, this
holds for all $k=p^{dj+1}$, $j\ge0$. The pair can depend on $k$.
In fact the conclusion holds throughout a reduced progression beyond
a threshold. Excluding the three pairs in $u$ for all sufficiently
large primes in the stated class would prove $\mathcal F$.

There is also a bound for any length. Fix $m\ge0$. Under failure
there are again $d>0$ and arbitrarily large such primes for which
every indicated power has at least

$$
  \boxed{2(m+1)\text{ retained edges among the }8m+6
                 \text{ edges beginning at site }21.}
$$

The first edge is $(21,22)$ and the last ends at $27+8m$.
The choice of $d$ and of the primes may depend on $m$.
This bounds changes already at $q-1$. The [nine-bit test](nine-bits.md)
gave a higher density at $q$.

## A local reason for persistence

Use the [paired notation](paired-rows.md) $E_i(x)=P(2i,2x)$,
$H_i(x)=P(2i,2x+1)$ and $D_i(x)=P(2i+1,2x+1)$.
Put $i=2k$, $b=2q+2$, $x_s=(b-1)i+2s$. The two bits
$G_s=H_{i-2}(x_s-2)$ and $B_s=D_{i-1}(x_s-2)$ are the upper
and fill bits of the [last update](FastTouch.lean).
For $k\ge12$, $3\nmid k$, $s\ge22$, $s+14\le k-b$, the game implies

$$
 \begin{gathered}
 v(s-2)=1,\quad G_{s-2}=0,\qquad
 v(s-1),v(s),v(s+1)=0,1,0,\qquad G_s=1,\quad B_s=0\\
 \Longrightarrow\quad u(s-1),u(s),u(s+1)=0,1,0.
 \end{gathered}
$$

The implication is unconditional, including the reading times.
[PulseCore](PulseCore.lean) supplies 62 deductions from 123 input
clauses. These are proof hints found using CaDiCaL. The [replay
tactic](FlowReplay.lean) turns them into an ordinary Lean proof.
[PulseSite](PulseSite.lean) instantiates the clauses on the actual
rows, including the shift from quotient $2q$ to $2q-2$.

Apply the [two-row arithmetic prescription](FlowOctet.lean) from
the nine-bit test. It forces $F(s)=[s\text{ even}]$ from 2 to
a prescribed endpoint $N$ and $G_s=[s\equiv2\bmod 4]$ on even
sites from 6 through $N$. Here $k>3N+100$ and $k\equiv2\bmod3$.
Take $s\ge22$ with $s\equiv2\bmod4$ and $s+5\le N$.
The [two-fill exclusion](FlowSeparate.lean) gives
$B_s=0$ or $B_{s+4}=0$.

At either uncovered center, the final one must be present in $v$.
The two odd neighbors have zeros already in $v$, by monotonicity of
this last update. Two sites earlier the upper bit is zero, so the
one there is also present in $v$. The local implication applies and
the same $010$ occurs at $q-1,q,q+1$. The phase theorem carries
it through every subsequent reading.

This proves the alternative at centers $s,s+4$.
Take $s=22,26,30$ for the two-center test. For the count use
$s=22+8j$ with $0\le j\le m$. Each block supplies two edges,
and the blocks are disjoint. [PulseTriple](PulseTriple.lean) and
[PulseCount](PulseCount.lean) check the positions, the unbounded
time statement and the sum.

## Why the first reading is different

A separate constraint comes from the actual initial triangle.
It does not follow just from the late recurrence. Let $s\ge5$,
$i=2k$, and $(2(s-3)+20)^2\le 2(k+1)$. The three signs

$$
 E_{2s}(i)=E_{2s+2}(i-2)=H_{2s+6}(i-6)=1
$$

imply $W_1(s-1)\le W_1(s)$. In the first quotient an ordinary
lag crosses the diagonal. The three signs remove two ordinary
possibilities and one diagonal possibility. The local moves then
exclude the descent at the second quotient.
[ThreePinsWindow](ThreePinsWindow.lean) supplies the initial triangle
and crossed moves. [ThreePins](ThreePins.lean) proves the implication.

Here $s=27,31$. The arithmetic alignment used above ensures that
$54,56,60,62,64,68$ all divide $k+1$ for $N=35$.
The small-row periods reduce the six required signs to

$$
 E_{54}(1078),\quad E_{56}(1228),\quad H_{60}(1312),\quad
 E_{62}(1486),\quad E_{64}(1532),\quad H_{68}(1760).
$$

[ThreePinsTable](ThreePinsTable.lean) extends the packed calculation
of [SecondTable](SecondTable.lean). The kernel verifies the recurrence
on the stored rows. [ThreePinsAligned](ThreePinsAligned.lean) checks
the six ones, the threshold and every congruence. Hence $W_1$ has
no descent at either 26 or 30.

## An event in the intervening readings

Choose a retained center $r=26$ or $30$. If $r=26$, the other
center can be taken from 30 and 34. If $r=30$, choose the other
one from 22 and 26. By [the drop projection](drop-keys.md)
there are $1\le j<q-1$ and $c\in\{r-1,r\}$ with the following
properties. There is no $10$ at $r,r+1$ at time $j$, and there
is a $10$ there at every time after $j$.
For $y=(2j+1)i+2c$, $Z=D_{i-1}\lor H_{i-1}$, at least one
of these tests in the preceding paired row holds.

* $E_{i-1}(y)=1$.
* $E_{i-1}(y+i)=0$ and $E_{i-1}(y+i+2)=1$.
* $Z(y+1)=1$ and either $Z(y-1)=0$ or $Z(y)=1$.

This localizes a necessary event. It leaves open how often these
events can occur. [PulseArrival](PulseArrival.lean) joins the
argument, including the alignment, progression and prime powers.

## Checks and attribution

See the [axiom reports](retained-axioms.txt) and the
[Lean replay instructions](README.md#verification-and-replay).
The two core results are `BCert.Row12.Neighbors.permanent` and
`BCert.Row12.Neighbors.primePassages`. The kernel audits of
these results use only `propext`, `Classical.choice` and
`Quot.sound`. No SAT solver is needed for the Lean build.

[check_pulse.py](check_pulse.py) checks the local proof hints in
plain Python. For a separate finite test,
[check_pulse.cpp](check_pulse.cpp) enumerates legal moves, including
the six small signs. Run from this directory.

```sh
c++ -O3 -std=c++17 check_pulse.cpp -o check_pulse
./check_pulse 960 > pulse.txt
python3 check_pulse.py pulse.txt
```

For $36\le k\le960$ none of the three required pairs occurred
in $u$. Row 888 has isolated ones at 30 and 34. It shows why merely
counting two among the four centers would be a different test.
At primes 107 and 383 one of 26 and 30 has a persistent triple
whose descent was absent at the first reading, so a single such
creation can occur. The local implication fired 23 times in the
separate scan from 12 to 960. These finite checks do not settle the
eventual question.

[make_table.py](make_table.py) recomputes and compares the small
packed table with the Lean source. It makes no changes to that source.

Developed by gitfalconhub with Codex. Independent agent work supplied
the crossed initial signs and checked the local transfer. The
[base definitions](../lean/BacherDefs.lean) credit Sudharsan
Rajendiran. See the [paired-row credits](paired-rows.md) for
Ho2ru and UlteriorAI, and the [frontier notes](README.md) for the
earlier arithmetic and game results used here. No priority claim
is made. The two-addition family and the full problem remain open
in this work.
