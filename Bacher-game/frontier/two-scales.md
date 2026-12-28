# How a few fixed positions control an unlimited last pile

[Result and test](unlimited.md) · [Prefix property](prefix-proof.md)

Write $Q(u,v,w)$ for P in $(1,u,v,w)$ and $R(u,v)$ for P in $(1,u,v)$. Permutations are allowed. P means a loss for the player to move, so one legal move to a P position proves N. We use the even quotient rule, the four moves for even positions and the second-row strip proved or cited in the [prefix argument](prefix-proof.md).

Fix even $a\ge4$, $x=3a$ and a positive even $h<a$. Assume

$$
Q(a,3a,7a-h),\qquad Q(x,3x,7x-h),
\qquad \neg R(x,h)\ \text{or}\ Q(x,4x,4x-h).
$$

We show that $Q(x,4x,8cx-1)$ fails for every $c>0$. The prefix property then proves goodness of the whole family. When $h=2$ and $a\equiv2\pmod4$, $x/2$ is odd. In the two-pile game $(2,x)$ there are exactly $x/2$ forced subtractions including the deletion. This gives N and the unit-anchor classification gives $\neg R(x,2)$.

## 1. From one shifted loss to an entire progression

For $y=a$ or $y=x$, write $E_y(s)=Q(y,3y,sy-h)$. We claim

$$
E_y(4j+3)\quad(j\ge1),\qquad
\neg E_y(s)\quad(s\ge4\text{ even}).
$$

The first loss is the assumed $E_y(7)$. For the next term $s=4j+3$, the position $Q(y,2y,sy-h-1)$ is P by the second-row strip, since $h+1<y$. This answers the two openings which take 1 from the top or $y$ from the middle. The two openings which subtract $y$ and $3y$ from the top are answered by subtracting the other amount to reach $E_y(s-4)$. This proves the progression. The even indices 4 and 6 are options from 7. Every later even index can move to one of the established terms by subtracting $y$ or $3y$ from the largest pile. See [SeedRows](SeedRows.lean).

There are two ways to obtain the further fact

$$
\neg Q(x,4x,(8n+5)x-h)\qquad(n\ge1).
$$

* If $Q(x,4x,4x-h)$ holds, then $Q(x,4x,(8n+4)x-h)$ holds for all $n\ge0$. For $n>0$ the unit opening on the top fails by the even quotient rule. The middle decrease fails by the even-index assertion, and subtracting $x$ from the largest is answered by the progression after dropping the middle. Two successive subtractions of $4x$ reach the previous term. This is [seedBetween](SeedRows.lean). Now subtract $x$ once from the position at $8n+5$.
* If $\neg R(x,h)$ holds, then $R(x,sx-h)$ holds exactly at even $s\ge1$. Indeed the two-pile games $(x,h)$ and $(x,x-h)$ both move to $(h,x-h)$, and adding $x$ to the second pile toggles the two-pile outcome. All entries are even, so the unit-anchor classification applies. For odd $s\ge3$ a direct duplicate-pile argument now gives $Q(x,x,sx-h)$. Deletion fails by the just established three-pile rule, taking one from the largest fails by the even quotient rule after reducing one $x$, and subtracting $x$ from the largest is answered by deletion. Decreasing either repeated $x$ by one is answered on the other. In particular $Q(x,2x,sx-h)$ fails. We finish this branch after step 3. See [SeedStart](SeedStart.lean).

## 2. Why four thirds appears

Fix $n\ge1$ and write $z_j=(8n+j)x$. Between $x$ and $2x$ we use the pile $4a=4x/3$. Two strips of P positions suffice.

| Position | Odd offsets |
| --- | --- |
| $Q(3a,4a,z_5-i)$ | $0<i<2a$ |
| $Q(3a,4a,z_7-i)$ | $0<i<h$ |

For the first strip the preceding even starting point $z_5-2a=(24n+13)a$ is N. Decreasing $4a$ to $a$ reaches $Q(a,3a,(24n+13)a)$, which is P by the unshifted third-row result.

For an odd target $w$ in either strip there are three even-quotient responses. The quotients of $w$ by $3a$ are $8n+4$ and $8n+6$, respectively. The quotients of both $w-3a$ and $w-4a$ by $4a$ are $6n+2$ and $6n+4$, respectively. These give the P positions

$$
Q(a-1,3a,w),\qquad Q(3a-1,4a,w-3a),\qquad Q(3a-1,4a,w-4a).
$$

They answer all moves except taking one from $w$. At the first odd position this last opening goes to the N starting point. Subsequently it is answered by going to the preceding odd position. This is [bridgeStep](DoubleSweep.lean).

To start the second strip, first prove $Q(3a,4a,z_6-h)$. Taking one from the top fails by the even quotient rule with quotient $6n+4$. Decreasing $4a$ by $3a$ reaches the excluded even index $24n+18$ at scale $a$. The other two top moves are answered by subtracting one more, reaching the first strip with offsets $h+1$ and $a+h+1$. Both are strictly below $2a$. Now $Q(3a,4a,z_7-h)$ fails by subtracting $3a$ from the top. This is the required starting point. See [SeedBridge](SeedBridge.lean).

## 3. Moving the middle pile up to the third row

For the same $w$ as in step 2 we get $Q(x,3x-1,w)$. Here the starting fact $\neg Q(x,4a,w-x)$ comes **directly** from the even quotients in step 2. It does not assume membership in either strip.

For clarity, [stepG](ChainBand.lean) says that for even $p>x$ and odd $v$ with $2p\le v+1$,

$$
\neg Q(x,p-2,v),\quad Q(x,p-1-x,v-x)
\quad\Longrightarrow\quad Q(x,p-1,v).
$$

A success lets the next even $p$ use it as a reply after decrementing the middle. Start at $4a$ with $v=w-x$ and use the step up to $2x$. The auxiliary positions $Q(x,p-1-x,w-2x)$ follow by the even quotient rule after interchanging the first two variable piles. Then start at $4a+x$ with $v=w$, since dropping the middle from $4a+x$ to $4a$ reaches the P position in step 2. The first iteration supplies all auxiliary positions for this second iteration up to $3x$. See [DoubleSweep](DoubleSweep.lean).

In the still-open branch of step 1 take $s=8n+5$. The new result at offset $h+1$ excludes $Q(x,3x,sx-h-1)$ by the middle decrement. The other three moves from $E_x(s)$ fail by step 1, namely the second-row exclusion and the even indices $s-1,s-3$. Hence $E_x(s)$ holds and rules out $Q(x,4x,z_5-h)$ by decreasing the middle by $x$. This finishes both branches.

## 4. The last two strips

We now prove $Q(x,4x,z_5-i)$ and then $Q(x,4x,z_7-i)$ for all odd $0<i<h$. In each case put $w=z_j-i$.

* Step 3 supplies $Q(x,3x-1,w)$, which answers either decrease of $4x$.
* The quotient of $w-4x$ by $4x$ is $2n$. Thus $Q(x-1,4x,w-4x)$ answers decreasing $x$ by 1 or subtracting $4x$ from $w$.
* After subtracting $x$ from $w$ in the first strip, the even quotient $2n$ rules out P. In the second strip subtract $x$ once more to reach the first strip.
* Taking one from $w$ goes to the preceding even starting position or is answered by the preceding odd position. At $z_5-h$ the required N result was proved above. At $z_7-h$ it follows by moving to $E_x(8n+7)$.

In particular $Q(x,4x,z_7-1)$ holds. This is a reply from $(1,x,4x,8(n+1)x-1)$ by subtracting $x$ from its largest pile. The case $c=1$ is covered by [noHighFour](ChainUpper.lean) because $x\ge12$. This completes the proof in [SeedFamily](SeedFamily.lean).
