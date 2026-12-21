"""An exact all-x verifier for Bacher cores (1,2,a), 2 <= a <= 160.

The cycle lengths are proposals. Each is validated by induction against
the original moves, including the transition from the finite interval.
"""
from functools import lru_cache
from itertools import combinations
from math import lcm

A = 160
T = 4096
if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

@lru_cache(None)
def children(c):
    result = set()
    for i,j in combinations(range(len(c)),2):
        z = list(c)
        z[j] -= z[i]
        result.add(tuple(sorted(x for x in z if x)))
    return result

@lru_cache(None)
def small(s):
    return not any(small(t) for t in children(s))

def repeat(word, length, total):
    assert total % length == 0
    return word * (((1<<total)-1)//((1<<length)-1))

def period(c):
    if len(c)==1:
        return 2
    if len(c)==2 or c[1]==1:
        return 2*c[-1]
    assert c[:2]==(1,2)
    return 4*(c[-1]//2)

@lru_cache(None)
def certify(c):
    assert c[0]==1 and c[-1]<=A
    sub = [certify(t) for t in children(c)]
    w = period(c)
    bits = sum(small(tuple(sorted(c+(x,))))<<x for x in range(1,A+1))
    choices = (1<<(T+w))-(1<<(A+1))
    for pre,cyc,p in sub:
        choices &= ~(pre | (repeat(cyc,p,lcm(w,p))<<T))
    # Greedy scan of all positions A < x < T + w.
    mask = 1 | sum(1<<v for v in set(c))
    for v in c:
        choices &= ~(bits<<v)
    while choices:
        b = choices & -choices
        bits |= b
        choices &= ~(b*mask)
    pre = bits & ((1<<T)-1)
    cyc = bits >> T
    assert cyc < (1<<w)
    # Check exact recurrence including the entire transition block from T.
    expected = (1<<(T+w))-(1<<(A+1))
    for p0,c0,l in sub:
        expected &= ~(p0 | (repeat(c0,l,lcm(w,l))<<T))
    for v in c:
        expected &= ~(bits<<v)
    assert expected == bits & ~((1<<(A+1))-1)
    # At x >= T+w, all x-v are in the periodic zone since w >= max(c).
    # Check all relative phases, using a full common period.
    assert w >= max(c)
    L = lcm(w,*(p for _,_,p in sub))
    whole = (1<<L)-1
    required = whole
    for _,cs,p in sub:
        required &= ~repeat(cs,p,L)
    target = repeat(cyc,w,L)
    for v in c:
        required &= ~((target<<v) | (target>>(L-v)))
    assert required == target, ("cycle fails",c,w,L)
    return pre,cyc,w

def P(c,x):
    pre,cyc,w=certify(c)
    return bool((pre>>x)&1) if x<T else bool((cyc>>((x-T)%w))&1)

if __name__=='__main__':
    for a in range(2,A+1):
        certify((1,2,a))
    print('All core cycles certified:',certify.cache_info().currsize)
    for a in range(4,A+1,4):
        c=(1,2,a)
        assert period(c)==2*a
        x0=((T+2*a-1)//(2*a))*(2*a)
        tail=P(c,x0)
        exceptions=[x for x in range(2*a,T,2*a) if P(c,x)!=tail]
        print(a,'P' if tail else 'N','exceptions',exceptions)
