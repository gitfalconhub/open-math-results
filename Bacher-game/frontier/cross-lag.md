# Comparing changes in two rows of Bacher's game

Here is a way to pay for certain local patterns in large rows using actual changes in a smaller row. All statements below concern the losing-position indicator $P(a,b)$ for piles $(1,2,a,b)$ in [Bacher's game](https://mathoverflow.net/questions/401753). They hold independently of the hypothesis in [seven-twentieths.md](seven-twentieths.md).

## The local implication

Use the [paired rows](paired-rows.md) $E_i(j)=P(2i,2j)$, $H_i(j)=P(2i,2j+1)$, $D_i(j)=P(2i+1,2j+1)$. Write

$$
I_k(r)=E_{2k}(2k+2r),\quad W^k_t(r)=E_{2k}(4kt+2r),\quad F_k(r)=W^k_{T_k}(r),\quad T_k=1+\lceil k/3\rceil.
$$

Suppose $r\ge3$, $b=2r+4$, $2k\ge b^2+b+5$ and put $i=2k$, $y=i+2r-2$. The three assumptions

$$
I_{k-1}(r)=I_k(r-1)=1,\qquad E_{i-4}(y+1)=0
$$

force

$$
E_{2r}(2k-2)=E_{2(r-1)}(2k)=0,\qquad I_k(r)=1-E_{2r}(2k).
$$

The calculation takes place in the [initial triangle](HeapTriangle.lean). Both subtraction terms matter, including $H_{j-i}(i)$ in the equation for $D_i(j)$. [RelayGame](RelayGame.lean) checks the smaller rows are in their settled phases at the required columns. There the two reflected inputs vanish at odd columns. At even columns on odd rows the ordinary reflected input is one, so the ordinary output vanishes.

For odd row and column indices $n,z$ in the calculation, $H_n(z)=1$ forces $E_{n-1}(z)=1$. Indeed $H_n(z)$ excludes $E_n(z)$ and $H_n(z-1)$. Also $E_n(z-1)=0$ and the ordinary reflected input at $z$ vanishes. Thus only the preceding row can block $E_n(z)$. Apply this observation to get zeros at $H_{i-1}(y-1)$, $H_{i-1}(y+1)$ and $H_{i-3}(y+1)$. The mixed equations then give $H_{i-1}(y)=1-D_{i-2}(y)$ and $H_{i-2}(y+1)=1-D_{i-3}(y+1)$. Consequently $D_{i-1}(y)=D_{i-2}(y+1)=0$ and $D_{i-1}(y+1)=1$. This excludes $H_i(y+1)$. At $(i,y+2)$ only the reflected ordinary input can now block a one. The other two claimed zeros follow directly from the two initial ones. See [RelayLaws](RelayLaws.lean) and [RelayRise](RelayRise.lean).

## Counting without charging the same edge twice

Let $A(k,r)$ be the indicator of the three assumptions together with $I_k(r)=0$. Each occurrence gives a rise from 0 to 1 in the smaller row. Suppose $r\ge5$, $a\ge1$, $t\ge T_r$ and $k(s)=2rt+s+1$, with the above size condition at $k(a)$. Then

$$
\sum_{s=a}^{a+n-1} (A(k(s),r)+A(k(s)+r,r)) \le
\sum_{s=a}^{a+n-1} |F_r(s+1)-F_r(s)|.
$$

Indeed the first term demands a rise, while the second term demands a fall on the very same edge. This follows from [the period and complement identities](RelayPeriod.lean). If $a+n<r$, [sandwich](RelayTriangle.lean) bounds the right side by any [preceding-row certificate](overlap.md) for this interval at $T_r$.

There is also a version using only terminal patterns, at the price of a correction. Test whether

$$
(F_{k-2}(r+1),F_{k-1}(r),F_k(r-1),F_k(r))=(0,0,0,1).
$$

Count this pattern in place of $A$ on the left, and add one on the right for each counted occurrence with $I=F$ at one or more of its four sites. In all other occurrences the initial bits are $1110$, so $I_{k-2}(r+1)=1$ supplies the required neighboring zero. This proves [doubleCount](RelayPairCount.lean), using [RelayCount](RelayCount.lean) and [RelayPair](RelayPair.lean). Corrections count occurrences with multiplicity.

## When a correction is compulsory

Return to $r\ge3$ with the size condition above. Assume $\lfloor k/r\rfloor$ is even, put $g=r(2r-3)$ and $k'=k+g$. If the four terminal bits above occur and $F_{k'}(r-1)=F_{k'+1}(r)=0$, at least one of the six sites has $I=F$.

Otherwise the local implication gives $E_{2r}(2k)=1$ and $E_{2(r-1)}(2k)=0$. Both $g/r$ and $(g+1)/(r-1)$ are odd integers. The first sign therefore toggles to zero at $k'$ and the second to one at $k'+1$. The quotient at $k'$ is odd, so $H_{2r}(2k')=1$. But the two further initial ones force $H_{2r}(2k')=0$ or $E_{2(r-1)}(2k'+2)=0$ by [RelayMixed](RelayMixed.lean). This contradiction is [RelayConflict](RelayConflict.lean).

At a site $(h,s)$ with $I_h(s)=F_h(s)$ there must be successive zeros in $E_{2h}(2hx+2s)$ at $x,x+1$ for some $1\le x<2T_h$. Adjacent ones are impossible and uninterrupted alternation would give opposite endpoints. See [RelayCharge](RelayCharge.lean) and [six](RelayPairCount.lean). This does not bound the number of corrections.

## Independent check and scope

Compile `c++ -std=c++17 -O3 check_relay.cpp -o check_relay` and run `./check_relay 719` with assertions enabled. The [checker](check_relay.cpp) computes from the legal moves and checks 5,057 eligible pairs starting at $r=4$. Among 1,623 tested edges, 21 visible occurrences were found. One at $k=164,r=6$ detects the fall from site 1 to 2 on row 6. All ten observed four-site terminal patterns needed correction. None of the 1,701 eligible shifted tests gave all six signs. The general six-site argument is a Lean implication. Its premise may be rare.

Developed by gitfalconhub with Codex. See the [base definitions](../lean/BacherDefs.lean) by Sudharsan Rajendiran, the [paired-row references](paired-rows.md) including Ho2ru and UlteriorAI, [QuickProbe](QuickProbe.lean), and the [axiom report](reach-relay-axioms.txt). These bounds leave the global question open.
