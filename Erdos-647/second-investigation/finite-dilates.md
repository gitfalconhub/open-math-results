# Simultaneous finite dilates and unrestricted progression steps

Write $P_K(n)$ for $n>K$ and $\tau(n-k)\le k+2$ for every $1\le k\le K$. Erdős already recorded that Schinzel's Hypothesis H gives infinitely many integers with any prescribed finite prefix. The same linear-polynomial construction controls all terms of one prescribed finite pattern of multipliers at once. [Original problem and attribution](https://www.erdosproblems.com/647) · [Schinzel and Sierpiński](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-aav4i3p185bwm)

**Claim under Dickson's conjecture.** Given any nonempty finite set $F$ of positive integers and integer $K\ge1$, there are infinitely many positive integers $d$ such that for every $m\in F$ and $1\le k\le K$,
$$
 \tau(md-k)=2\tau(k)\le k+2.
$$
An arbitrary fixed positive divisibility condition on $d$ can be imposed as well.

Choose $W$ divisible by all of $1,\dots,K$ and by the prescribed factor of $d$. Discard duplicates from the finite set of linear polynomials
$$
 L_{m,k}(t)=(mW/k)t-1 .
$$
All have positive leading coefficient and constant term $-1$. Hence they are primitive, and for any prime $p$ choosing $t=0\bmod p$ prevents every value from vanishing modulo $p$. The linear prime-tuples conjecture therefore provides arbitrarily large $t$ for which every distinct $L_{m,k}(t)$ is prime. Put $d=Wt$. Since all the primes eventually exceed $K$, $md-k=kL_{m,k}(t)$ yields the asserted exact divisor count. All proper divisors of $k$ are at most $k/2$, yielding $2\tau(k)\le2+2\lfloor k/2\rfloor\le k+2$.

Thus, under Dickson, for each prescribed progression length $h$ and each finite prefix length $K(h)$ there is a step $d_h$ such that **all** terms $d_h,2d_h,\ldots,hd_h$ pass that prefix. A uniform density bound tending to zero over all steps and all initial terms would contradict this conjecture for finite-prefix tests. This argument has no implication of an all-shifts witness for #647. The step varies with the finite pattern. Choi's published research artifact gives the earlier and stronger full-candidate bound for consecutive integers. [Choi, November 2026](https://github.com/debussie/erdos647-small-values/blob/main/research/Proof.tex)

**Unconditional finite-prime statement.** For any finite prime set $S$ choose $d$ divisible by $p^{1+\max_{k\le K}v_p(k)}$ for every $p\in S$. For all $m\ge1$ with $md>K$, and every $k\le K$, one has $v_p(md-k)=v_p(k)$ at each $p\in S$. Thus the usual necessary test using twice the divisor count of the $S$-part never exceeds $2\tau(k)$ anywhere on that progression. It says nothing about prime factors outside $S$.

**Small unconditional example.** With $d=35\,965\,970\,040$, all six integers $md$ for $1\le m\le6$ pass the first two tests, with exact divisor counts 2 and 4. This follows by trial division for the nine distinct integers $md/k-1$, $1\le m\le6,1\le k\le2$. The search example illustrates the two quantifiers in the claim. It is a finite example and no extremal property is asserted.

The earlier fixed-window implication is well established. No claim of historical novelty is made for its simultaneous extension or for the finite-prime corollary.
