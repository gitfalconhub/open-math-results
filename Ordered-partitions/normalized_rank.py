"""Exact normalized Hall test on the boundary-set quotient of consecutive ranks."""
from fractions import Fraction
from itertools import combinations
from math import factorial
from prefix_hall import MaxFlow, counts

def cdf_rank(n,k,s,levels):
    from math import comb
    return Fraction(comb(n,s) * sum(levels[s][j] * levels[n-s][k-j]
        for j in range(1,k) if j<=s and k-j<=n-s),levels[n][k])

def orbit(n,cuts):
    starts=(0,)+cuts
    ends=cuts+(n,)
    denominator=1
    for a,b in zip(starts,ends):
        denominator*=factorial(b-a)
    return factorial(n)//denominator

def certified(n,k,p):
    small=list(combinations(range(1,n),k-1)); large=list(combinations(range(1,n),k))
    idx={a:i for i,a in enumerate(small)}
    offset=len(small);source=offset+len(large);sink=source+1;target=p[n][k]*p[n][k+1]
    g=MaxFlow(sink+1)
    for i,a in enumerate(small):g.edge(source,i,orbit(n,a)*p[n][k+1])
    for i,b in enumerate(large):
        g.edge(offset+i,sink,orbit(n,b)*p[n][k])
        for j in range(len(b)):g.edge(idx[b[:j]+b[j+1:]],offset+i,target)
    return g.flow(source,sink,target)==target

if __name__=='__main__':
    p=counts(120)
    print('n; exact normalized matching between two and three blocks')
    for n in range(3,14):
        holds=certified(n,2,p)
        assert holds==(n<=11)
        print(n,holds)
    for n in (12,13):
        s=n//2
        coarse=cdf_rank(n,2,s,p);fine=cdf_rank(n,3,s,p)
        print('boundary witness',n,s,coarse,fine)
        assert coarse>fine
    for k in range(2,8):
        good=[n for n in range(k+1,121) if any(cdf_rank(n,k,s,p)>cdf_rank(n,k+1,s,p) for s in range(1,n))]
        print('first one-boundary witness for k',k,min(good) if good else None)
