# Which move changes the answer?

This is an AI-assisted partial result by gitfalconhub for [Bacher’s game](https://mathoverflow.net/questions/401753). It studies a necessary pattern for failure of the [two-addition test](variation.md). It leaves the infinite-set question open.

## Why it matters

In the [counting argument](variation.md), the absence of any late partner forces a prescribed answer at every marked site. Our next job is to bound the number of places where the game itself could produce those answers. The final periodic rule allows any complementary half-word. To restrict it, we need to know **how it started**.

The new result looks backward from a change in the final answer. In one direction, there are three apparent moves that might have caused it. Exactly one type remains possible once the timing is known. The proof does not give a bound for the frequency of these events.

## Reading a column through time

Use [the paired-row notation](paired-rows.md) for losing positions $E_i(j)=P(1,2,2i,2j)$ and $H_i(j)=P(1,2,2i,2j+1)$. The recurrence and its application to the game are [already proved](Row12Rules.lean). Fix $k>1$, $i=2k$ and $1\le r<k$. Observe the column at $j=it+2r$ as $t$ goes from $1$ to $n=i+2$.

For $t\ge2$, call time $t$ an **interruption** if at least one of these entries is true.

| Mask value | Entry |
|---|---|
| 1 | $E_{i-1}(j)$ |
| 2 | $E_i(j-1)$ |
| 4 | $H_i(j-1)$ |

The mask adds the values for all true entries. An interruption sets $E_i(j)$ to false. Otherwise that entry is the opposite of its value one time step earlier. Define the time stamp $a_r$ to be the last interruption. When there are none, use 0 if the first entry was true and 1 otherwise. For every $t\ge\max(1,a_r)$ through $n$, the entry is true exactly when $t+a_r$ is odd. The endpoint $n$ is even, so $F_k(r)=a_r\bmod 2$. [RowInterrupt](RowInterrupt.lean) proves existence, uniqueness, and the connection to the ordinary four-pile position, including the initial cases.

## A change whose right interruption comes later

Take two neighboring sites $r,r+1$ with stamps $a<b$, opposite parity and $b\ge2$. At time $b$, write $j=ib+2(r+1)$. The left bit $E_i(j-2)$ is true since $b+a$ is odd. The right site is interrupted. [RowCauses](RowCauses.lean) eliminates $E_i(j-1)$ using the left bit. For even $b$, the entry $H_i(j-1)$ is forbidden because its quotient is even.

[RowEcho](RowEcho.lean) handles the harder odd case. Suppose $E_{i-1}(j)$ was true. Look ahead one time step at $E_i(j+i-1)$. Its three ordinary blockers vanish.

* $E_{i-1}(j+i-1)$ can move to $E_{i-1}(j)$ by subtracting $i-1$ in row coordinates.
* $E_i(j+i-2)$ can move to $E_i(j-2)$ by subtracting $i$.
* $E_i(j-1)$ can also move to $E_i(j-2)$.

Thus $E_i(j+i-1)$ or $H_i(j+i-2)$ must hold. The first would give a later interruption at the right site. For odd $b$ the next step exists since $n$ is even, and the second is forbidden because the next quotient is even. This excludes $E_{i-1}(j)$ at odd $b$.

In summary, at every such change the exact mask is **1 for even $b$ and 4 for odd $b$**. At an even $b<n$ there is the further requirement $H_i(j+i-2)$. The restriction to the last interruption is essential. At $i=54,j=180$ an earlier odd step has $E_i(j-2)$ and $E_{i-1}(j)$ true with $H_i(j-1)$ false. Later steps override it.

## A later interruption on the left

Here $a>b$, where $a$ is the left time and $b$ the right time. Take $a\ge2$ and put $j=ia+2r$. No restriction on the parity of the difference is required. [RowDescent](RowDescent.lean) proves that at least one of the following happens.

1. The times differ by exactly one and $E_i(j+1-i)$ is true. This is the middle ordinary entry in the earlier block, at the right stamp.
2. $E_{i-1}(j+1)$ is true and $E_{i-1}(j)$ is false.
3. The time $a$ is odd, $H_i(j)$ is true and $H_i(j-1)$ is false.

Indeed $E_i(j)$ is false from the left interruption. The right stamp is in the past, so $E_i(j+1)$ is false too. Apply the move recurrence at $j+1$. The remaining three possibilities give the list. In the first case, if time $a-1$ exceeded $b$ and was at least 2, the entry would itself be a newer interruption on the right. When $a=2$ and $b=0$, the initial right entry is true, excluding the entry immediately before it by an ordinary subtraction of 2 in the original game. This supplies the boundary case.

Consequently, when $a$ is even and $a\ge b+2$, the mask is **exactly 2**. The first and third alternatives are excluded, the second excludes the previous row at $j$, and the mixed entry at $j-1$ is banned by the even quotient. The one-step exception in the general list is real. At $k=116,r=34$ the stamps are 29 and 28, the left mask is 5 and the right mask is 2. Both the second and third alternatives are then excluded.

## What is still needed

Let $A_k$ count adjacent marks as in [the counting proof](variation.md#a-second-local-test) and $B_k$ the number of starts with both prescribed game bits. The Lean predicate **Candidate** gives a larger set of possible starts, with count $C_k$. It uses only the later stamp’s parity, the ordering and restrictions on the right source. It permits the special initialization $b=1$. The unconditional relation is $B_k\le C_k$. If any adjacent marked pair is outside the candidate set, a partner exists. The finite certificate **localPartner** takes any finite set of adjacent marks and any strictly smaller cover of its candidate starts. The stronger source restriction in **sharp** applies to actual changes. A start that is only a candidate need not be a change.

One sufficient target is $C_p/p\le1/4-\varepsilon$ along arbitrarily large primes in each reduced odd class. Another route is to use the positions of the marked pairs directly. The uniform test $4C_p<p$ fails at 47 in the checked range starting at 37. At 47 we have $A=8$, $B=6$, $C=13$ but six marked pairs lie outside the cover, so that example does have a partner. The finite witness test does not imply an asymptotic bound.

## Reproduction

The regular [replay](README.md#verification-and-replay) includes RowInterrupt, RowCauses, RowEcho and RowDescent in that order. All twelve [named Lean results](interruption-axioms.txt) depend only on standard axioms. The finite outputs below are separate.

The C++ trace adapts [the paired-row sampler](probe_rows.cpp). The comparison file comes from the independent [direct game sampler](probe_moves.cpp). Run the [trace](interruption_trace.cpp) and [checker](interruption_check.py) in this directory with assertions enabled, a C++17 compiler and Python 3.9 or newer.

~~~sh
tmp=$(mktemp -d)
c++ -std=c++17 -O2 interruption_trace.cpp -o "$tmp/trace"
c++ -std=c++17 -O2 probe_moves.cpp -o "$tmp/moves"
"$tmp/trace" 127 > "$tmp/trace.txt"
"$tmp/moves" 127 > "$tmp/moves.txt"
python3 -B interruption_check.py "$tmp/trace.txt" "$tmp/moves.txt"
~~~

There are 8,000 verified final bits for $3\le k\le127$, 7,875 neighboring pairs, and 492 qualifying increases, split into 231 even and 261 odd right stamps. There are also 1,147 descents with left time at least 2. Of these, 178 have even left time and drop at least two steps. [Exact finite output](interruption-results.txt). The direct sampler checks the final bits. The trace derives the intermediate masks from the recurrence.

The row law builds on work by Ho2ru and the anchored triple results by UlteriorAI. For references see [paired rows](paired-rows.md), [partners](partners-proof.md) and [the counting proof](variation.md). No priority claim is made.
