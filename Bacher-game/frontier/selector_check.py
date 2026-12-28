"""Small independent check on original game positions, including all legal moves.

Run with Python 3. The last two sites of each augmented window extend
past the observed word to complete one full lag of stride-two edges.
"""
import sys
sys.setrecursionlimit(8192)
from functools import lru_cache

@lru_cache(None)
def losing(z):
    for i,u in enumerate(z):
        for j,w in enumerate(z):
            if i!=j and u<=w:
                x=list(z)
                x[j]-=u
                if losing(tuple(sorted(a for a in x if a))):
                    return False
    return True

def variation(z):
    return sum(x!=y for x,y in zip(z,z[1:]))

def check(k):
    i=2*k
    m=i-1
    T=2*(1+(k+2)//3)
    def f(r,j):
        return losing((1,2,r,j))
    def y(j):
        return f(2*i,2*j)
    def p(j):
        return f(2*m,2*j)
    def gate(j):
        return (j//i)%2==1 and not (f(2*m+1,2*j+1) or f(2*m,2*j+1))
    def mask(j):
        return p(j) or gate(j-1) and not (gate(j-2) and p(j-2))
    x0=2*i+2
    top=i*T+2
    end=[y(j) for j in range(top,top+i+1,2)]
    word=''.join(str(int(x)) for x in end[:-2])
    runs=[]
    for start in range(x0,top+i+1,i):
        jlist=range(start,top+i+1,2)
        prev=[y(j) for j in range(start-i,start+1,2)]
        seq=[mask(j) for j in jlist]
        infinity=len(jlist)+1
        costs=[infinity,infinity]
        costs[int(seq[0])]=0
        for j in jlist[1:]:
            free=not p(j) and not gate(j-1)
            blocked=p(j) or (gate(j-1) and not gate(j-2))
            u,v=costs
            costs=[min(u if free else infinity,v+1),
                   min(v if blocked else infinity,u+1)]
        assert min(costs)==variation(seq)
        separate=variation([p(j) for j in jlist])+variation([gate(j-1) for j in jlist])
        def phase(j):
            return y(j)^y(j-i)^mask(j)
        adjusted=variation(prev)+variation(seq)+phase(jlist[-1])-phase(start)
        assert variation(end)<=adjusted
        assert variation(seq)<=separate+1
        runs.append((variation(prev),variation(seq),separate,adjusted))
    return word,variation(end),runs

print('k   F   augmented_changes   initial_cut   three_levels_before_end')
for k in range(5,19):
    word,last,data=check(k)
    print(k,word,last,data[0],data[-4])
