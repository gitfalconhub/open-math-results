"""Summarize the assertions and rates of check_flow.cpp.

Run 'python3 check_flow.py flow.txt' in this directory. The C++ program
performs the pointwise checks and evaluates every starting reading.
"""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import sys


def main(path):
    count = Counter()
    no = []
    outcomes = []
    first = []
    final = []
    times, seventh, fails = [], [], []
    seen = set()
    for line in Path(path).read_text().splitlines():
        (k,a,n,T,V,s,seed,price,early,mismatch,passing,signed,
         local,kept,triple,both,effective,raw,carried,
         left,initial,projection,charged,new,loss,at7,cost7,miss7,var7) = map(int, line.split())
        horizon = (k+2)//3+1
        assert (k,a,n,T) not in seen
        seen.add((k,a,n,T))
        assert 5<=k and 1<=a and a+n<k and 1<=T<=horizon
        assert 0<=V<=n and 0<=early<=n and 0<=mismatch<=n+1
        assert local == (T-1)*n+(T-1)*(T-2)//2
        assert 0<=both<=kept<=local and 0<=carried<=raw<=local
        assert 0<=effective<=new<=charged<=left+projection
        assert new<=initial+projection and 0<=triple<=local
        assert 0<=passing<=T and 0<=s<=T and 0<=signed<=T
        assert bool(s)==bool(passing)
        if s:
            assert V<=2*(seed+price)+1 and 3*(2*(seed+price)+1)<n
        count.update(cases=1,starts=T,edges=local,triple=triple,kept=kept,
                     physical=raw,overlap=both,continued=carried,
                     created=new,lost=loss)
        if a!=1 or n!=k-2 or T!=horizon:
            continue
        outcomes.append(k)
        assert 0 <= miss7 <= n+1 and abs(var7-V) <= 2*miss7
        assert V <= 2*(at7+cost7)+1
        seventh.append((Fraction(at7+cost7,n),k,at7,cost7,miss7,var7,V))
        if 7*(at7+cost7)>n:
            fails.append(k)
        if not s:
            no.append(k)
            continue
        first.append((Fraction(s,k),k,s))
        times.append((T-s,k))
        if mismatch:
            final.append((mismatch,k,s,early,V,seed,price))
            assert abs(early-V)<=2*mismatch
    assert outcomes==list(range(5,k+1))
    assert count["cases"]==sum(
        (j+2)//3*(j-1)*j//2+(j-1)*j//2 if j<=30 else 3
        for j in range(5,k+1))
    print("Rows", len(outcomes), "max k", k)
    print("Totals", dict(count))
    print("Strict one third on full row via earlier bound", len(first))
    print("No witness to this test", no)
    print("Failures at one seventh", len(fails), "last 16", fails[-16:])
    for lo in (35,100,250,400,600):
        rows = [x for x in seventh if x[1] >= lo]
        if not rows:
            continue
        print("From k", lo, "largest estimate/n, k, seed, fee, mismatches, early V, V",
              max(rows), "distinct pairs of words", sum(x[4] > 0 for x in rows))
    if first:
        print("Maximum and minimum first qualifying s/k", max(first), min(first))
        print("Largest saving in readings", max(times))
    if final:
        print("Different early and final words", len(final))
        print("Largest discrepancy, k,s,early V,final V,seed,price", max(final))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(sys.argv[1])
