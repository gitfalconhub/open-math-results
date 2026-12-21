"""Complete the fixed-seed proof with cycles certified by cycles.py."""
from cycles import P, small, children, T, period
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def test(z,x):
    return P((1,z),x) and P((1,2,z),x)

# Combine the two core tests, checking through a full joint cycle after T.
for z, residual in [(12,{0}),(72,{4,12,16,56,68,100})]:
    assert period((1,z))==period((1,2,z))==2*z
    start = 19 if z==12 else 410
    for x in range(start,T):
        for c in ((1,z),(1,2,z)):
            assert P(c,x)==P(c,x+2*z)
    for x in range(4,T+2*z,4):
        if x==z:
            continue
        if z==12 or x>409:
            assert test(z,x)==(x%(2*z) in residual)
    print("Allowed tail for",z,"mod",2*z,sorted(residual))

# For x divisible by 24, the second test fails after the four exceptions.
assert T>409
tail=[x for x in range(T,T+144) if x%24==0 and test(72,x)]
assert not tail
candidates=[x for x in range(24,T,24) if x!=72 and test(72,x)]
assert candidates==[96,120,240,264]
for x in candidates:
    s=(1,2,12,72,x)
    assert all(small(c) for k in range(1,5) for c in combinations(s,k))
    wins=sorted(c for c in children(s) if small(c))
    assert small(s)==(x==96)==(not wins)
    print(x,"all 30 proper tests pass, winning moves",wins)
print("PASS: unique extension 96. No hereditary set of six or more contains 1,2,12,72.")
