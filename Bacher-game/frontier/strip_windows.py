"""Summarize the prediction test printed by strip_check.cpp.
Python 3.9 or later. Use normal assertion-enabled execution.
"""
from fractions import Fraction
from math import isqrt
import sys

def switch_count(word):
    return sum(c != d for c, d in zip(word, word[1:]))

def phased(word):
    previous = None
    fees = 0
    for r, bit in enumerate(word, 1):
        if bit != '?':
            phase = int(bit) ^ (r % 2)
            fees += previous is not None and phase != previous
            previous = phase
            yield r, fees

def maximum(word):
    return len(word) - 1 - max((q for _, q in phased(word)), default=0)

def interval(word, limit):
    # Use only intervals with both endpoints pinned. For each
    # right endpoint minimize 10*fees-7*r on all eligible left pins.
    marks = list(phased(word))
    left, best, witness = 0, None, None
    for r, cost in marks:
        while left < len(marks) and marks[left][0] + limit <= r:
            a, saved = marks[left]
            trial = 10*saved-7*a, a, saved
            if best is None or trial < best:
                best = trial
            left += 1
        if best is not None and 10*cost-7*r > best[0]:
            _, a, saved = best
            witness = a, r-a, r-a-cost+saved
            break
    if witness:
        a, n, c = witness
        assert n >= limit and 10*c < 3*n
        assert maximum(word[a-1:a+n]) == c
    return witness

def odd_window(word, limit):
    # A window of 2*n sites starting on an odd index has n odd sites.
    n = (limit+1)//2
    marks = [0]
    for i in range(0, len(word)-1, 2):
        marks.append(marks[-1] + (word[i]=='1'))
    return max((marks[i]-marks[i-n], n, 2*(i-n)+1)
               for i in range(n,len(marks)))

def report(path):
    tests = {}
    with open(path) as inp:
        assert next(inp).split() == ['#','k','changes','budget1','budget11','F']
        for line in inp:
            index, actual, thin, wide, word = line.split()
            k = int(index)
            assert k == len(tests)+5
            assert len(thin) == len(wide) == len(word) == k-1
            assert set(word) <= {'0','1'} and switch_count(word)==int(actual)
            assert all((a=='?' or a==b) and (b=='?' or b==c)
                       for a,b,c in zip(thin,wide,word))
            q = isqrt(k-1)+1
            u = interval(thin,q)
            m,n,r = odd_window(thin,q)
            assert (2*n)**2 >= k and r+2*n <= k
            assert m == thin[r-1:r-1+2*n:2].count('1')
            tests[k] = (u, maximum(wide), Fraction(m,n), maximum(thin))
    assert tests
    print('Last row', max(tests))
    print('Last failure with width one on a long interval',
          max((k for k,(u,_,_,_) in tests.items() if u is None),default=None))
    print('Last failure with width eleven on the whole row',
          max((k for k,(_,v,_,_) in tests.items() if 10*v>=3*(k-2)),default=None))
    print('Last failure to exceed 60 percent on odd sites',
          max((k for k,(_,_,r,_) in tests.items() if 5*r<=3),default=None))
    if max(tests)>=100:
        print('Minimum best odd fraction after 99',
              min((r,k) for k,(_,_,r,_) in tests.items() if k>=100))
        print('Short width on the whole row, largest fraction after 99',
              max((Fraction(m,k-2),k) for k,(_,_,_,m) in tests.items() if k>=100))
    return tests

if __name__ == '__main__':
    report(sys.argv[1])
