"""Direct-move exports and a separate exact binary-word identity check."""
from pathlib import Path
from argparse import ArgumentParser
from itertools import product
from collections import Counter

def variation(v):
    return sum(x != y for x,y in zip(v,v[1:]))

def touch(v,u,s):
    for j in range(s,len(v)):
        if v[j]: return True
        if j>=len(u) or not u[j]: return False
    return False

def identity(v,w):
    assert len(v)==len(w) and all(x<=y for x,y in zip(v,w))
    end=w[-1] and not v[-1]
    joined=not v[0] and touch(v,w,0)
    gaps=sum(v[r] and not v[r+1] and touch(v,w,r+1) for r in range(len(v)-1))
    head=w[0] and not touch(v,w,0)
    new=sum(not w[r] and w[r+1] and not touch(v,w,r+1) for r in range(len(v)-1))
    assert variation(w)+end+joined+2*gaps==variation(v)+head+2*new
    return end+joined+2*gaps

def check_game(fast_path,twin_path):
    full={}
    for row in twin_path.read_text().splitlines():
        k,F=row.split()
        k=int(k)
        assert k==len(full)+5 and len(F)==k-1 and set(F)<={'0','1'}
        full[k]=list(map(int,F))
    out=Counter()
    rates={}
    active=[]
    for line in fast_path.read_text().splitlines():
        a,b,c,*rest,F,W=line.split()
        k,q=int(a),int(b)
        assert k==12+len(rates) and q==k//3
        assert set(W+F)<={'0','1'}
        v,w=list(map(int,W)),list(map(int,F))
        assert len(v)==k-1 and full[k]==w and variation(w)==int(c)
        # earlyCarried identifies this suffix with W_q^(k-1), also for k divisible by 3.
        u=full[k-1][2*q:]
        assert len(u)==k-2*q-2
        merge=identity(v,w)
        rise=[r for r in range(1,len(u)) if not u[r-1] and u[r]]
        complete=[r for r in rise if not v[r-1] and not touch(v,u,r)]
        triple=[r for r in rise if r<2+k%3 or not u[r-2]]
        kept=[r for r in complete if r in triple]
        head=u[0] and touch(v,u,0)
        refund=head+2*(len(rise)-len(kept))
        assert variation(w)+merge+refund<=variation(v)+variation(u)+u[-1]
        price=variation(v)+variation(u)+u[-1]-refund
        assert price==variation(v)+(u[0] and not head)+2*len(kept)
        rates[k]=price
        if kept: active.append((k,kept))
        out.update(rows=1, sites=k-1, changed=sum(a!=b for a,b in zip(v,w)),
                   upper_rises=len(rise), pass_lower=len(complete), pass_triple=len(triple),
                   retained=len(kept), head_on=u[0], head_skipped=head, merge_saving=merge)
    assert rates
    print('Game range',min(rates),max(rates))
    print(dict(out))
    print('Last rows reaching each threshold',[(f'{x}%',max([k for k,t in rates.items()
        if 100*t>=x*(k-2)],default=None)) for x in (30,24,20,15)])
    print('First five rows keeping a rise', active[:5])

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Assertions must be enabled")
    total=0
    for n in range(1,9):
        for code in product(range(3), repeat=n):
            v=[x==2 for x in code]
            w=[x>=1 for x in code]
            identity(v,w)
            total+=1
    print('Exact ordered word-pair identities:',total)
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("fast",type=Path,help="stdout from fast_check.cpp with bound K")
    parser.add_argument("twin",type=Path,help="stdout from twin_moves.cpp with bound at least K")
    args=parser.parse_args()
    check_game(args.fast,args.twin)
