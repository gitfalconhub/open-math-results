# Counting individual admissions above an odd anchor

In [Bacher’s game](https://mathoverflow.net/questions/401753), write $P$ for a position losing for the first player. Let $a$ be any positive odd number, $d=3a+1$ and $k>0$. We test an individual addition $kx$ to $\{ka,kd\}$ by requiring all seven nonempty subsets of $\{ka,kd,kx\}$ to lose.

Write $W(x)=P(a,d,x)$. Fix $J\ge d$ beyond which $P(a,2a+1,x)$ holds exactly on odd inputs. The middle-row argument then shows that above $J$ all odd inputs of $W$ fail, and its even inputs toggle under the shift $d$.

The [odd-anchor proof](odd-anchors.md) supplies both the required parity cutoff and the hit at a multiple of $2d$ for every positive odd $a$. [OddLeast.lean](OddLeast.lean) composes the results.

## Exact count and period

For any $x>J$, consider the $2a$ candidates $k(x+id)$ with $0\le i<2a$. The number of admissible candidates is

$$
\begin{cases}
(a+1)/2,&x\text{ even and } P(x,d)=W(x),\\
0,&\text{otherwise}.
\end{cases}
$$

The full test repeats with period $2ad$ in the normalized variable $x$. If a single multiple $u>J$ of $2d$ has $W(u)=1$, all multiples of $2ad$ above $J$ pass, and $2ad$ is the least eventual period.

## Proof

Scaling preserves each outcome. The pair $(a,d)$ loses because subtracting $a$ three times leaves $(a,1)$, which wins for the first player. It remains to check the new pairs $(x,d)$ and $(x,a)$ and the triple $W(x)$.

On even inputs the first pair and the triple both toggle under shift $d$. Agreement leaves exactly one parity of $i$ for which both pass. For this parity the remaining pair test runs through $(y+2dj,a)$ for $0\le j<a$, where $y=x$ or $y=x+d$. Modulo $2a$, these even arguments advance by two. They therefore visit every even residue exactly once.

The zero residue passes the pair test. Each pair of nonzero opposite even residues contains exactly one passing residue. Indeed, the earlier reflection lemma rules out two passing opposite residues. If both failed, translating both by $a$ would give two passing opposite residues again, now odd. There is no nonzero even residue fixed by negation because $a$ is odd. The count is $1+(a-1)/2$.

The period $2ad$ preserves all three tests. A hit at one sufficiently large multiple of $2d$ gives hits of $W$ at every multiple of $2d$ above $J$ by toggling twice. At a multiple of $2ad$ both pair tests pass as well. Any eventual period $p$ of the full test then generates a progression of successes starting at an arbitrarily large multiple of $2ad$. Applying the earlier `PairWindow.aligned` result separately to both fixed heaps yields $2a\mid p$ and $2d\mid p$. Since $a,d$ are coprime this gives $2ad\mid p$.

## Formal scope

`BCert.OddFamily.scaled` uses the stated lower-row parity hypothesis. `BCert.OddFamily.count`, `BCert.OddFamily.period` and `BCert.OddFamily.sharp` can be applied directly with the verified middle-row properties. The last theorem also takes the single aligned triple hit. These statements are for fresh heaps divisible by $k$, with no compatibility assertion about simultaneous new additions.

The proof uses the earlier pair reflection and progression results in `Reflect`, the game scaling proof, and the three-heap recurrence attributed in the odd-row note. For earlier fixed-seed periodicity see [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/blob/631b851bb1f56e4a00c457f55e4ba6ba0c321606/results/bacher-subtractive-euclid-maximal-triple/PROOF.md), [Yuanhongde Wang](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm), and the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753).

Compile against `OddThree`, `Scaling` and `Rigidity` and the project’s earlier modules in this order.

~~~sh
for m in OddFamilyCount OddFamilyBase OddFamily OddFamilySharp
do
  lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
~~~

The [Lean axiom audit](axioms.txt) for these theorems lists only `propext`, `Classical.choice` and `Quot.sound`.
