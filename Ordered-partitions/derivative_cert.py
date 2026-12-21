"""Rational inequalities for the finite interval of renewal parameters."""
from fractions import Fraction as F
from math import factorial

def lower_exp(a):
    j=int(a)
    x=a-j
    e_lower=sum(F(1,factorial(k)) for k in range(14))
    return e_lower**j * sum(x**k/factorial(k) for k in range(11))

def positive(a,b,s,ea):
    m=F(s)/b
    if not 1<m<2 or not s<=F(7,5)*a:
        return False
    # For r>=3, (r+1-m)/(r-m)<=2 and (1+1/r)^s<=(4/3)^s.
    if 2*F(4,3)**s >= ea/100:
        return False
    lower=m-1-(2-m)*F(2)**s/ea-F(100,99)*(3-m)*F(3)**s/ea**2
    return lower>0

def run():
    left=F(9)
    target=F(101)
    intervals=[]
    while left<target:
        ea=lower_exp(left)
        best=None
        for s in range(int(left)+1,int(F(7,5)*left)+1):
            x=F(2)**s/ea
            y=F(100,99)*F(3)**s/ea**2
            limit=s*(1+x+y)/(1+2*x+3*y)
            b=min(target,F(int(20*limit),20))
            if b<=left or not positive(left,b,s,ea):continue
            if best is None or b>best[0]:best=(b,s)
        assert best is not None,(left,'no certified continuation')
        b,s=best
        intervals.append((left,b,s))
        left=b
    assert intervals[0][0]==9 and intervals[-1][1]==101
    return intervals

if __name__=='__main__':
    for a,b,s in run():print(f'[{a}, {b}]   boundary at {s}')
