# How changes in a row constrain good four-element sets

In [Roland Bacher’s game](https://mathoverflow.net/questions/401753), call a
set **good** if every nonempty finite subset is a loss for the player to
move. Let $\mathcal F$ assert that there is an infinite set of integers
above 2 such that **any two** of them together with 1 and 2 make a good
four-set. All fifteen nonempty subsets of each four-set are tested.

We give an unconditional lower bound on the number of good fourth
heaps for a fixed third heap. We also prove a constraint on the game
if $\mathcal F$ fails. Under that hypothesis one must see many changes
and many distinct losing positions in specific locations, with a bound
on how far to search. **The existence of this family is still open.**
Bacher's full question would also require larger subsets.

## A finite guarantee

Let $P(a,b)$ mean a loss on the four heaps $1,2,a,b$. For $K\ge5$ put
$T=1+\lceil K/3\rceil$ and $F_K(r)=P(4K,4(2KT+r))$ at $1\le r<K$.
This is the [eventual answer](earlier-rows.md) at these residues.
$V_K(a,h)$ counts changes on the $h$ adjacent edges from $a$ to $a+h$.

Write $K=2u+1$ for odd $u$. Say that $z$ is marked modulo an odd integer
$Q$ if $0<z<Q$, it is coprime to $Q$, and its least positive inverse
modulo $Q$ is even. Take any list of distinct odd $n\ge3$ satisfying

* $(4n+16)^2\le2(K+1)$ and $\lfloor u/n\rfloor$ odd,
* $n$ marked modulo $u$,
* $r,r+1,r+2,r+3$ all marked modulo $K$, with $r=2n-2$.

Call each such group of tests a packet. Let $s$ be the number of
packets and let $[a,a+h]\subseteq[1,K-1]$ contain all the four-site
intervals. Among the $4s$ different candidate fourth heaps

$$
 H_K(z)=4\big(2K(K+1)+z+K[z\text{ even}]\big)
 \qquad (r\le z\le r+3)
$$

at least
$$
 \boxed{\max\big(0,\lceil(4s-V_K(a,h)-1)/2\rceil\big)}
$$
give good sets $\{1,2,4K,H_K(z)\}$. Any proved upper bound on $V$,
such as [the variable-time estimate](time-paths.md), may replace it.

**Proof.** At a marked site the [partner test](PinChoice.lean) is
equivalent to $F_K(z)\ne[z\text{ even}]$. This follows by lifting an
even $z$ to $z+K$, which toggles both the two-heap and four-heap
answers. Candidates are distinct because $z$ is recoverable modulo
$K$. Split each interval into its two disjoint adjacent pairs. At
every pair with both candidates unsuccessful we see a 10 in $F_K$.
An interval with $V$ changes has at most $(V+1)/2$ such drops because
rises and drops alternate. The $2s$ pairs are disjoint, so each
remaining pair gives a different successful heap. See
[per_pair and outer_family](PinPairs.lean). Only the outer marks are
needed for this counting argument.

## If all four candidates fail

Each site $z$ also gives a test with **third heap** $4z$.
The set with last heap $4(K+z)$ for even $z$, or $4K$ for odd $z$,
is good exactly when the eventual reading in row $z$ at offset $K$
disagrees with $[z\text{ even}]$. The size bound puts that reading
in the periodic part of the smaller row. In the middle row $z=2n$
there is a further candidate $\{1,2,8n,4(K-1)\}$. Failure of both
middle-row candidates is equivalent to an actual 01 in the eventual
word of row $2n$ at offsets $K-1,K$. These are
[reciprocal tests](ReciprocalRise.lean).

Suppose the four outer tests and the extra candidate at $4(K-1)$
all fail. In addition to the final 1010 we obtain a specified losing
position on $1,2,4K-2,b$ or $1,2,4K-1,b$. In a collection of disjoint
packets satisfying these failures, all the assigned last heaps $b$ are
different. See [Packet.alternative](PinChoice.lean) and
[remaining_keys](PinScore.lean).

Here is why the initial condition matters. Let $E_i(j)=P(2i,2j)$,
$H_i(j)=P(2i,2j+1)$ and $W_t(z)=E_{2K}(4Kt+2z)$. If either final drop
is missing in some $W_t$ with $1\le t<T$, use its last creation step in
[the distinct-position argument](drop-keys.md). Otherwise both drops
are already present in $W_1$. The missing extra candidate forces
$E_{4n}(4u)=0$ by the two-heap condition and scaling. The odd quotient
therefore gives $H_{4n}(4u)=1$ by the paired-row law. This single crossed
bit rules out simultaneous absence of all three possible preceding-row
keys at the first sample. The [local contradiction](PinLogic.lean) is
connected to the [actual moves](PinWindow.lean) and the
[first sample](PinGame.lean). In both cases the key site is in
$[r-1,r+2]$ and [its last heap determines its location](PinBand.lean).
No assumption on the initial word is needed.

## A quantitative consequence for an infinite family

If $\mathcal F$ fails, there exist fixed integers $R\ge2$, $D\ge4$,
$A,C\ge2$ and a reduced progression of odd $K\equiv14\bmod15$ above a
cutoff with the following property. For **every** $m,X\ge0$ there is
a $K$ in the progression with

$$
 X<K\le X+AC^m,\qquad R+Dm<K,
$$

such that all $m$ disjoint intervals starting at $r_i=R+Di$ for
$0\le i<m$ have the pattern 1010 in $F_K$. Each also has a distinct
preceding-row witness as above. Every subinterval of complete bands
satisfies

$$
 V_K(R+Da,Db)+1\ \ge\ 4b \qquad (a,b\ge0,\ a+b\le m).
$$

Thus every sufficiently large dyadic interval $(X,2X]$ contains a
row with logarithmically many required witnesses. Take the largest
$m$ with $AC^m\le X$. The constants depend on the hypothetical failure.
This gives a much shorter interval in the word than the power-length
windows in the [one-third estimate](third.md). The density here depends
on $D$.

**Proof.** The [no-hit progression](MirrorRows.lean) at scale one
inside the class $14\bmod15$ gives an odd modulus $M$ divisible by 15
and residue $\alpha$ with $\alpha\equiv14\bmod15$. At all marked sites in
these rows the eventual bit equals the evenness indicator. Independently,
the same argument at scale two inside $n\equiv2\bmod15M$ gives a
[fixed grid](PinGrid.lean) of even $r_i=2n_i-2$ such that the eventual
bit in row $r_i+2$ at $r_i$ is 1. See [last_pin](PinArithmetic.lean).

Put $N=R+Dm$ and let $B$ be the least common multiple of integers
$1\le v\le N$ coprime to $M$. Choose $K\equiv\alpha\bmod M$ with
$K\equiv-1\bmod 2B$ by the [Chinese remainder theorem](PinCRT.lean).
Then $30B\mid K+1$. For $r_i=2+30Mq$ the four sites have the forms

$$
 2+30Mq,\quad 3(1+10Mq),\quad 4+30Mq,\quad 5(1+6Mq).
$$

After removing the displayed factors 3 and 5, each is coprime to $M$.
So $2z\mid K+1$ at all four sites, by [four_sites](PinFactors.lean).
For $2\le z<K$ this gives the even inverse $(K+1)/z$. The central
divisibility also [transfers the smaller-row bit](PinGame.lean) to the
same crossed input as before, once $(2N+20)^2\le2(K+1)$.
[obtain_stripe and local_load](PinStrip.lean) give the pattern, the
distinct witnesses and the count on every subinterval.

Finally the [Chebyshev estimate in Mathlib](PinLCM.lean) gives $B\le c^N$
for an absolute $c$. The search cost, including the lower cutoff, is
at most $(2N+20)^2+\mathrm{cut}+4MB$. This is bounded by $AC^m$
with $A,C$ fixed, as in [cost](PinCost.lean). The final statements are
[Grid.bounded and Grid.dyadic](PinDensity.lean).

There is also a [written estimate for five inverse tests](five-mark-windows.md)
giving order $\sqrt K$ witnesses on a selected unbounded sequence of
rows. Its analytic part is separate from the Lean verification here.

## Verification and credits

[63 audited Lean results](five-marks-axioms.txt) use only the standard
axioms or a subset. See [replay instructions](README.md#verification-and-replay).
For a finite check run `python3 five_marks.py` from this directory.
The [script](five_marks.py) compares modular inverses with grouped
legal moves on two heaps. Through $K=50000$ it finds 2,605 packets in
1,966 rows, including 469 rows with multiple packets. The first packet
is $(503,3)$, the first row with two is 1343 at $n=3,7$, and the first
with $4n\nmid K+1$ is $(2279,11)$. This check is arithmetic only.

Work by gitfalconhub with Codex and independent agent checks. Based on
the [paired-row results and credits](earlier-rows.md), including Ho2ru
and UlteriorAI, and the problem formalization by Sudharsan Rajendiran.
No priority claim is made.
