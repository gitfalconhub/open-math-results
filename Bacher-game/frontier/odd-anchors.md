# The exact period for an infinite family of starting pairs

Consider [Roland Bacher’s game](https://mathoverflow.net/questions/401753). A P position is a loss for the player to move. Call a set good if every nonempty finite subset is P. Repeated heaps can occur during play.

Choose a positive odd integer $a$, put $d=3a+1$, and let $k$ be a positive integer. The starting pair is $\{ka,kd\}$. We test individual additions of the form $kx$ with $x>d$. This is a test on all seven nonempty subsets of the enlarged set.

**The least eventual period in $x$ is exactly $2ad$. Every positive multiple of $2ad$ works as $x$, starting with $2ad$ itself.** The starting pair is good. For any good set containing this pair, only finitely many of its members of the form $kx$ can have $x$ odd. The threshold can be chosen independently of the set and of $k$.

| Starting pair at $k=1$ | Least eventual period | Examples of allowed third heaps |
| --- | ---: | --- |
| 1 and 4 | 8 | 8, 16, 24 |
| 3 and 10 | 60 | 60, 120, 180 |
| 5 and 16 | 160 | 160, 320, 480 |
| 7 and 22 | 308 | 308, 616, 924 |

Each entry in the last column works individually. The result says nothing about adjoining them all at once. For $k>1$ the period is in the argument $x$, where the new heap is $kx$. This leaves off-scale additions outside the test. Infinite existence in Bacher’s question remains open.

## Two more precise tests

Write $P(u,v)$ and $P(u,v,t)$ for the ordinary losing predicates on pairs and triples.

* For **every** $m>1$, the addition $x=dm$ works exactly when $m$ is even and $P(a,m)$ holds. There is no waiting time in this formula.
* For every sufficiently large $x$, take the $2a$ candidates $x+id$ for $0\le i<2a$. The number that work is $(a+1)/2$ if $x$ is even and the two bits $P(x,d)$ and $P(a,d,x)$ agree. Otherwise it is zero. This counts an arithmetic progression of candidates with spacing $d$.

For the pair 3 and 10 we also have an [exact list from the start](odd-good.md) along with the cases 3 and 4, and 3 and 16.

## Why the lower triple eventually detects odd numbers

Set $w=a+1$ and $b=2a+1$. Then $d=a+b$. Use the rows

$$
R(t)=P(a,w,t),\qquad U(t)=P(a,b,t),\qquad W(t)=P(a,d,t).
$$

For $0<u<v<t$ the game rule gives

$$
P(u,v,t)=\neg P(u,v-u,t)\land\neg P(u,v,t-u)\land\neg P(u,v,t-v).
$$

The move from $w$ to $1$ rules out $R(t)$ at every positive odd $t$, by the unit-heap triple theorem. At every positive even $r$ the same recurrence gives $R(r+w)=1-R(r)$.

For $a>1$ there are arbitrarily large even $r$ with both $R(r)$ and $R(r+2)$ true. Otherwise on a tail two adjacent even sites could never both be hits. They could never both be misses either, by the toggle. Strict alternation in steps of two would force $w\equiv2\pmod4$ and would extend back to every positive even input by the period $2w$. Thus $a\equiv1\pmod4$ and $a\ge5$. But $R(w)$ is false since deleting a duplicated $w$ leaves the P pair $(a,w)$, whereas $R(2)$ is true. These are the same residue modulo four.

To see the last claim, first $P(2,3,t)$ is true for $t\equiv3\pmod4$. The base $t=3$ follows by direct moves. In going from $t$ to $t+4$, the option to $(2,1,t+4)$ fails, the option to $(2,3,t+2)$ can move back to $(2,3,t)$, and the option to $(2,3,t+1)$ can reach $(2,1,t+1)$. Here $P(2,1,n)$ holds precisely at multiples of four. Now the three moves from $(2,a,a+1)$ lead to

* $(2,a-2,a+1)$, which can move to $(2,a-2,3)$,
* $(2,a,a-1)$, which can move to $(2,1,a-1)$,
* $(2,a,1)$, already known to be a first-player win.

Thus all three options fail the P test.

The unit rule gives $U(1)$. An odd hit at $t$ propagates to $t+d$ since $R(t+d)=0$ and moves back to $t$ exclude the other two options. It can also propagate to $t+2b$ when $R(t+2b-a)$ holds. Indeed, one option from that target can move into this $R$ hit, another goes to $t+b$ which can return to $t$, and the fixed-heap option is an odd $R$ miss.

We can make the extra step available by first advancing by a multiple of $d$. The gcd of $d$ and $2w$ divides four, and the two adjacent even hits of $R$ cover both even classes modulo four. The Chinese remainder theorem aligns one of those hits with the required input. As $\gcd(2b,d)=2$, these extra steps reach all odd classes modulo $d$. Ordinary steps by $d$ fill their tails. Subtracting $a$ rules out every sufficiently large even input. For $a=1$ the conclusion already follows from the unit rule.

This proves $U(t)$ exactly at odd $t$ above some threshold. The pair $(a,b)$ itself is a first-player win. The point of this intermediate row is its effect on $(a,d)$.

## A progression that starts at the boundary

The pair $(a,b)$ fails the P test because two subtractions reduce it to $(a,1)$, which fails for odd $a$. On $(a,b,b)$ the options are deletion to that failed pair and subtraction to $(a,w,b)$, an odd $R$ miss. Thus $U(b)=1$ and propagation gives

$$
U(b+jd)=1\qquad(j\ge0).
$$

The pair $(a,d)$ is P by one more subtraction, so $W(d)=0$. For $m\ge1$, put $t=(m+1)d$. Then $U(t-a)=1$ by the progression. This excludes both $U(t)$ and $W(t-a)$ by direct moves. Only $W(t-d)$ is left in the recurrence, giving

$$
W((m+1)d)=1-W(md),\qquad W(md)=[m\text{ even}].
$$

The argument on this progression needs no eventual estimate. In fact the [general lemma](OddTrack.lean) works whenever $(a,b)$ fails and $P(a,b-a,b+j(a+b))$ fails for every $j\ge0$, for any $0<a<b$.

For $x=dm$, the pair with $d$ accepts exactly even $m$. For even $m$ the pair with $a$ has the same outcome at $dm$ and $m$ since $dm-m=3am$ is divisible by $2a$. This proves the promised test and the success of every positive multiple of $2ad$.

## Exact period and formal statements

The eventual odd rule for $U$ blocks every sufficiently large odd $W$ input. On even inputs $W$ then toggles with shift $d$. The pair with $d$ toggles by the same shift and the pair with $a$ has period $2a$. Hence $2ad$ is a period. By starting at large successful multiples of $2ad$, any eventual period must be divisible by both $2a$ and $2d$ by the [earlier progression lemma](Reflect.lean). Since $a$ and $d$ are coprime, this gives the lower bound. The [counting argument](odd-family.md) explains why exactly $(a+1)/2$ candidates pass when the two bits agree at an even input.

| Lean source | Verified result |
| --- | --- |
| [OddNeighbor](OddNeighbor.lean), [OddNext](OddNext.lean) | `BCert.OddRow.twice_plus_one` proves eventual parity for every odd $a$. |
| [OddGoodNext](OddGoodNext.lean) | `BCert.OddRow.next_obstruction` applies to an arbitrary good set containing the two scaled anchors. |
| [OddTrack](OddTrack.lean), [OddTrackNext](OddTrackNext.lean) | `multiples_sum` and `next_multiple` prove the exact triple law for all positive multipliers. |
| [OddExact](OddExact.lean) | `BCert.OddFamily.on_multiples` and `every_aligned` prove the full seven-subset tests. |
| [OddLeast](OddLeast.lean) | `BCert.OddFamily.least` and `uniform` prove the least eventual period and uniform count without a lower-row or alignment assumption. |

Use [replay.sh](replay.sh) as in the [verification instructions](README.md#verification-and-replay). The [axiom report](axioms.txt) for these theorems contains only `propext`, `Classical.choice` and `Quot.sound`. The separate [direct-move checks](check_odd.py) are small finite tests. The proof does not rely on them.

## Related work

The recurrence and game convention follow the sources in the [project credits](README.md#sources-and-credit). The argument uses the unit-heap rule studied by [UlteriorAI](https://github.com/lefttosolve2/open-math-agents/pull/157099). The sum step, second step and congruence argument adapt yuka30240’s note 2764544 on the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753) to odd inputs. The proof here supplies the initial hit, rules out strict alternation at this boundary and derives the exact multiple and period results. A Gemini Helium High agent in the Antigravity desktop app suggested investigating odd rows with first heap three. The all-odd-anchor argument and Lean verification were developed with OpenAI Codex under gitfalconhub. No claim of priority is made.

See also the [general propagation criterion](odd-three.md), [paired failure argument](symmetric.md) and [directional path reduction](two-fronts.md). For higher rows they give conditional criteria.
