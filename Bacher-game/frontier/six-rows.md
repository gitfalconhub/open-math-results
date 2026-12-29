# Two prescribed centers and four fifteenths of the edges

For Roland Bacher’s [game](https://mathoverflow.net/questions/401753), write $P(a,b)$ when $(1,2,a,b)$ is losing for the player to move. Put
$$
 W_t^k(s)=P(4k,4(2kt+s)),\qquad q=\lfloor k/3\rfloor,\qquad F_k=W_{q+1}^k.
$$
An ordinary edge has endpoints $s,s+1$, with no wraparound. A retained edge has the same ordered unequal pair at every $t\ge q-1$. A retained center $s$ has the triple $010$ on $s-1,s,s+1$ at every such time.

Let $\mathcal F$ mean there is a strictly increasing infinite sequence of integers above two such that adjoining any two of them to 1 and 2 makes all fifteen nonempty subsets losing. The full question requires every nonempty finite subset.

## The two tests

Suppose $\mathcal F$ fails. Fix $N$. There is a reduced arithmetic progression of $k$ above a cutoff such that $k>3N+100$, $k\equiv359\bmod360$ and, for every $r\le N$ with $r\equiv35\bmod120$,

* **Both** $r-5$ and $r-1$ are retained centers.
* At time $q-2$, sites $r,r+1$ cannot both be ones.

The first two centers are 30 and 34. The [earlier test](retained-changes.md) forced at least one center in each eligible pair. These two centers are now specified in advance.

For every fixed $m\ge1$ the failure hypothesis therefore forces
$$
 \boxed{\text{at least }32m\text{ retained edges from site }29\text{ to site }29+120m.}
$$
At each $t\ge q-1$ the fraction changing on that interval is at least $4/15$. There is a positive $d$ such that arbitrarily large primes $p\equiv359\bmod360$ satisfy the test simultaneously for all rows $k=p^{dj+1}$, $j\ge0$. The progression and $d$ can depend on the requested length. The interval length here is fixed before taking $k$ large. The [one-third theorem](third.md) concerns much longer intervals at the final reading. This result counts changes with the same direction at all the indicated readings.

The [count](LeftSixCount.lean) uses only two new centers per 120 edges. Take $r=35+120h$. In the first eight edges starting at $r-6$, the two centers give four retained edges. In the remaining 112 edges take the fourteen disjoint pairs of possible centers
$$
 (r+3+8j,r+7+8j),\qquad 0\le j<14.
$$
Each supplies a retained triple by [PulseTriple](PulseTriple.lean). Its two edges are disjoint from those in every other pair. Thus each block contributes $4+28=32$ edges. The [previous count](PulseCount.lean) using only the pair alternatives had limiting fraction $1/4$.

## The four extra rows

Set $a=r-9$. In addition to the [two earlier prescriptions](nine-bits.md), the proof imposes ten entries of four ordinary final words. Here the entries within a row are read in the order shown.

| Row | Sites | Values |
|:---|:---|:---|
| $k-2$ | $q+a-1,\ q+a+2,\ q+a+5,\ q+a+8$ | 1010 |
| $k-3$ | $a-2,\ a+2,\ a+6$ | 101 |
| $k-4$ | $2q+a-4,\ 2q+a+1$ | 10 |
| $k-5$ | $q+a-1$ | 1 |

The earlier prescriptions are $F_k(s)=[s\text{ even}]$ for $2\le s\le N$ and $F_{k-1}(2q+s)=[s\equiv2\bmod4]$ for even $6\le s\le N$. The [two-row proof](FlowLine.lean) handles these after the four extra rows have been treated.

### Why the six rows can be synchronized

Use $U=60(x+1)$, $k=U-1$. For each label $g=1,\ldots,6$ let $n_g=U/g-1$. Its physical row is $U-g=gn_g$. Start with
$$
 x>3N+100,\qquad x\equiv-1\pmod{2(6(N+13))!}.
$$
Each $n_g$ is an odd unit modulo the initial modulus. The [progression construction](LeftSixCourse.lean) preserves all six units through the four extra rows.

For $d=3,4,5,6$, the entries above in row $dn_d$ have site $d v$, where $0<v<n_d$ and $3v=T n_d+c$ with $13\le c\le N+10$. In order through the four rows, $T$ is $1,0,2,1$. For example the first entry of the first row has $3v=q+a-1=n_3+a-1$. Since $2c\mid n_d+1$, the integer $3(n_d+1)/c$ is an even inverse of $v$ modulo $n_d$ strictly between zero and $n_d$.

At such a mark a failure of $F_{dn_d}(dv)=[v\text{ even}]$ gives an odd positive lift $y\equiv v\bmod n_d$ passing both the pair test and the scaled four-heap test by [FlowMarks.mismatch](FlowMarks.lean). To make the future primitive index at label $d$ congruent to $y$, refine the progression by
$$
 x'+1\equiv(x+1)(y+1)\pmod{n_d}.
$$
CRT applies because $n_d$ is a unit modulo the current modulus. For every $1\le g\le6$ the new index satisfies
$$
 3g n'_g\equiv d(c+3)-3g\pmod{n_d}.
$$
The right side is positive and at most $6(N+13)$, hence divides $n_d+1$. Consequently each $n'_g$ is a unit modulo $n_d$, as required for the refined progression. The [protection calculation](LeftSixMarks.lean) also checks the inverse and the endpoint inequalities.

Parity gives $n'_d\equiv y\bmod 2n_d$. Raising the cutoff now supplies all fifteen subset tests between the chosen physical row and each later row at the same label by [UnitRows](UnitRows.lean). An infinite succession of these refinements at one label would give $\mathcal F$. Thus a refinement exists without such hits at that label. Treat labels $6,5,4,3$ successively. The [transition](LeftSixLine.lean) to the remaining two labels uses $n=n_2=30x+29$ and $k=2n+1$. Changing a modulus $M$ for $x$ to $30M$ for $n$ preserves both needed units, and [FlowBoth](FlowBoth.lean) finishes the two-row step.

[LeftSixProfile](LeftSixProfile.lean) checks nine of the ten entries. [LeftSixTwin](LeftSixTwin.lean) checks the first one on row $k-2$, gives the reduced progression for $k$, and uses the primes-in-progressions theorem with Euler’s totient as exponent step.

## How the local proofs read the game

Write $i=2k$, $X=2(q-1)i+2r$, and $E_b(z)=P(2b,2z)$. [Left35Profile](Left35Profile.lean) and [Left35Game](Left35Game.lean) translate the arithmetic entries into actual ordinary bits in the existing [paired-row stencil](PackStencil.lean). The surface coordinate $(A,t,z)$ is row $i-A$ and column
$$
 (2q+1-t)i+2(s+1)+z-24.
$$
For the eastern center take $s=a$. [Left35Packed](Left35Packed.lean) yields $010$ at $r-1$ in both $W_{q-1}$ and $W_q$, together with
$$
 E_i(X-i)=1\quad\text{or}\quad E_{i-1}(X-2i+2)=1.
$$
The first disjunct forbids $W_{q-2}(r)=1$ by the lag. The second forbids $W_{q-2}(r+1)=1$ by the neighboring row. This proves the additional exclusion.

For the western center take $s=a-4$. [Left30Game](Left30Game.lean) translates the additional bit and reuses twelve of the previous inputs. [Left30Packed](Left30Packed.lean) yields $010$ at $r-5$ at both readings. For both centers the [phase theorem](PulseTriple.lean) and $F_k$ give the same triple at every later time.

## Verification and credits

The principal Lean results in the namespace BCert.Row12.Neighbors.Six are twinProgression, twinPrimes, Twin.passage, fourFifteenths and family_of_small. The last result gives a sufficient condition for $\mathcal F$. It suffices to exhibit one fixed $m$ and a threshold beyond which every prime $p\equiv359\bmod360$ has fewer than $32m$ changes at time $\lfloor p/3\rfloor-1$ on the indicated edges. In particular, the earliest such test has 120 edges and asks for fewer than 32 changes. We have not proved that upper bound for all sufficiently large primes in this class.

CaDiCaL supplied local proof hints. The existing [FlowReplay](FlowReplay.lean) tactic builds ordinary proofs from the two lists of hints. No external solver is needed for Lean. Running `python3 check_six.py` next to the Lean sources and [check_apart.py](check_apart.py) independently checks the two sets of premises, the propagation reasons, and example geometries and arithmetic coordinates. The finite checks do not establish the theorem for all rows.

| Local proof | Atoms | Premises | Derived clauses | Propagation reasons |
|:---|---:|---:|---:|---:|
| Eastern center and earlier exclusion | 1,165 | 1,256 | 634 | 2,868 |
| Western center | 654 | 679 | 362 | 1,413 |

Developed by gitfalconhub with Codex. The [base definitions](../lean/BacherDefs.lean) credit Sudharsan Rajendiran. The [axiom report](six-axioms.txt) covers 27 named theorems. See the [replay instructions](README.md#verification-and-replay) and the [paired-row credits](paired-rows.md) for Ho2ru and UlteriorAI and the [frontier notes](README.md) for the earlier determinant and progression results. The new arithmetic adapts [FlowCourse](FlowCourse.lean), [FlowBoth](FlowBoth.lean), [FlowAlign](FlowAlign.lean) and [FlowLine](FlowLine.lean). The retained-edge argument uses [PulseTriple](PulseTriple.lean) and [PulseCount](PulseCount.lean). No priority claim is made. The two-addition family and Bacher’s full question remain open in this work.
