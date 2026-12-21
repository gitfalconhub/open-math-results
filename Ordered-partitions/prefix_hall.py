"""Exact ranks, projected to boundary positions among the first d spacings."""
import argparse
import math
from collections import deque
from functools import lru_cache

class MaxFlow:
    def __init__(self,n): self.g=[[] for _ in range(n)]
    def edge(self,a,b,c):
        x=[b,c,None]; y=[a,0,x]; x[2]=y
        self.g[a].append(x);self.g[b].append(y)
    def flow(self,s,t,limit):
        total=0
        while True:
            q=deque([s]); level=[-1]*len(self.g);level[s]=0
            while q:
                u=q.popleft()
                for v,c,_ in self.g[u]:
                    if c and level[v]<0: level[v]=level[u]+1; q.append(v)
            if level[t]<0: return total
            i=[0]*len(self.g)
            def visit(u,m):
                if u==t: return m
                while i[u]<len(self.g[u]):
                    e=self.g[u][i[u]];v,c,reverse=e
                    if c and level[v]==level[u]+1:
                        sent=visit(v,min(m,c))
                        if sent: e[1]-=sent;reverse[1]+=sent;return sent
                    i[u]+=1
                return 0
            while flow:=visit(s,limit): total+=flow

def counts(n):
    p=[[1]]
    for i in range(1,n+1):
        last=p[-1];p.append([0]+[k*((last[k] if k<i else 0)+last[k-1]) for k in range(1,i+1)])
    return p

def projected(n,k,d,p):
    @lru_cache(None)
    def tail(n,k,u):
        if not 1<=k<=n: return 0
        return p[n][k]-sum(math.comb(n,a)*p[n-a][k-1] for a in range(1,min(u,n-k+1)+1))
    out=[]
    for mask in range(1<<d):
        digits=mask;last=0;mult=1
        while digits:
            bottom=digits&-digits;j=bottom.bit_length()
            mult*=math.comb(n-last,j-last);last=j;digits-=bottom
        out.append(mult*tail(n-last,k-bin(mask).count('1'),d-last))
    assert sum(out)==p[n][k]
    return out

def inspect(n,k,d,p):
    left=projected(n,k,d,p);right=projected(n,k+1,d,p)
    # An upward-closed family E can contribute its coarse elements together
    # with all fine elements outside E. Maximize coarse(E)-fine(E).
    w=[a-b for a,b in zip(left,right)]; m=len(w); g=MaxFlow(m+2); positive=sum(max(0,x) for x in w)
    for s,v in enumerate(w):
        if v>0: g.edge(m,s,v)
        if v<0:g.edge(s,m+1,-v)
        for j in range(d):
            u=s|(1<<j)
            if u!=s:g.edge(s,u,positive+1)
    best=positive-g.flow(m,m+1,positive+1)
    gain=best-max(0,sum(w))
    if gain:
        seen={m};q=[m]
        for a in q:
            for b,c,_ in g.g[a]:
                if c and b not in seen: seen.add(b);q.append(b)
        mins=[s for s in range(m) if s in seen and all(s^(1<<j) not in seen for j in range(d) if (s>>j)&1)]
        print('WITNESS',n,k,gain,mins,flush=True)
    return gain

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('n',type=int);ap.add_argument('d',type=int);ap.add_argument('tries',type=int);args=ap.parse_args()
    p=counts(args.n)
    tests=[]
    for n in range(max(args.d+2,16),args.n+1):
        r=p[n];k=max(range(1,n+1),key=r.__getitem__)
        for j in (k-1,k):
            if j>=n:continue
            tests.append((n*abs(r[j]-r[j+1])/max(r[j],r[j+1]),n,j))
    for _,n,j in sorted(tests)[:args.tries]:
        if inspect(n,j,args.d,p):break
    else:print('No excess in',min(len(tests),args.tries),'exact adjacent-rank comparisons; prefix',args.d,'up to n=',args.n)
