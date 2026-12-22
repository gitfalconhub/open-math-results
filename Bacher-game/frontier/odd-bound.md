# How soon the odd-anchor period works

Let $a$ be a positive odd integer. In [Bacher’s game](https://mathoverflow.net/questions/401753),
write $P$ for a loss by the player to move. Define

$$
J(a)=a+(3a+2)(a+1)\frac{3a-1}{2}.
$$

For **every $n>J(a)$**, the three-heap position $(a,2a+1,n)$ is P
exactly when $n$ is odd. The bound is sufficient and may be much larger
than necessary.

This also gives a concrete starting point for the [odd-anchor family](odd-anchors.md).
For $d=3a+1$, $k>0$ and $x>J(a)$, the test of all seven nonempty subsets
of $\{ka,kd,kx\}$ has period $2ad$ in $x$, and every successful $x$ is even.
Among $x+id$ for $0\le i<2a$, precisely $(a+1)/2$ work if $x$ is even
and $P(x,d)$ agrees with $P(a,d,x)$. Otherwise none works. These are
individual additions.

## Two bounded alignments

Take coprime positive odd $a<b$, set $u=a+b$, $v=2b$ and $p=b-a$,
and suppose the intermediate row $R(t)=P(a,p,t)$ has the following
properties above a threshold $J$.

* All odd arguments fail.
* On even arguments, a shift by $p$ reverses the outcome.
* Arbitrarily far out there are two hits at even arguments two apart.

Suppose $P(a,b,r)$ holds for odd $r$ with $r+u>J$ and $r+v-a>J$.
The sum-step and extra-step arguments in [OddAdvance.lean](OddAdvance.lean)
allow an advance by $u$ from each odd hit $x\ge r$, and an advance
by $v$ if $R(x+v-a)$ holds. The two inequalities allow the seed itself
to lie below $J$.

First advance by $u$ until the extra step is available. Since
$\gcd(u,2p)$ divides four, one of the two even hits two apart has the
required residue modulo this gcd. Solve the congruence modulo $2p$ by
the Chinese remainder theorem. The number of $u$-steps can be reduced
modulo $p$ since $u$ is even and the intermediate row has period $2p$
on the relevant even inputs. Thus one extra step costs at most
$v+u(p-1)$ in total progress.

For an arbitrary odd target residue modulo $u$, one can choose the
number of extra steps modulo $u/2$ because $\gcd(v,u)=2$. The intervening
$u$-steps do not change this residue. Each odd residue therefore has a
successful representative at most

$$
T=r+\bigl(v+u(p-1)\bigr)(u/2-1).
$$

Every odd $n\ge T$ follows by further sum steps. For every even
$n\ge T+a$, subtraction of $a$ gives a successful odd site. Thus the
full parity law holds for $n>T+a-1$.

## Specialization

For $a>1$, take $b=2a+1$, $J=a$, and $r=1$. The unit-heap rule gives
the seed, and the previously verified neighboring-row theorem gives the
three intermediate-row properties. Substitution yields $T+a-1=J(a)$.
When $a=1$ the unit-heap rule gives the parity law directly. The later
counting and period statements use the existing proofs with this explicit
value of the threshold.

For the higher row $(a,4a+1,z)$, an odd hit with $z+5a+1>J(a)$
is enough for the same quantitative argument. This is a conditional test.
No such hit for every odd $a$ is claimed here.

## Sources

The game uses Sudharsan Rajendiran’s formulation. The two-step argument
and residue approach follow yuka30240’s note 2764544 on the
[Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753)
and their adaptation in [OddSteps](OddSteps.lean) and [OddAdvance](OddAdvance.lean).
The neighboring row and unit seed use [OddNext](OddNext.lean).
The all-subset application uses [OddLeast](OddLeast.lean). The additional
argument here bounds both alignment indices and tracks the resulting
onset explicitly.

## Lean verification

[OddBoundWalk](OddBoundWalk.lean) and [OddBoundAdvance](OddBoundAdvance.lean) give the quantitative propagation theorem. [OddBoundNext](OddBoundNext.lean) proves the displayed threshold. [OddBoundGood](OddBoundGood.lean) applies it directly to the scaled good-set obstruction and count. Its `four_step` theorem retains the stated hypothesis of a sufficiently late odd hit. All of these results use only standard axioms in the [Lean audit](axioms.txt).
