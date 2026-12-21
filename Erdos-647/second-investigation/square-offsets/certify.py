"""Exact finite arithmetic supporting the square-offset reductions for Erdős 647."""
from math import gcd, isqrt, prod

W = 360360


def factor(value):
    factors = {}
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            factors[divisor] = factors.get(divisor, 0) + 1
            value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        factors[value] = 1
    return factors


def tau(value):
    return prod(exponent + 1 for exponent in factor(value).values())


def paired_witness(n, max_shift=100, divisor_bound=2000):
    """If d divides m and m>d², divisor pairing gives at least 2*tau(d) divisors."""
    for k in range(1, min(max_shift + 1, n)):
        m = n - k
        for d in range(1, min(divisor_bound, isqrt(m - 1)) + 1):
            if m % d == 0 and 2 * tau(d) > k + 2:
                return k, d
    return None


def smooth_candidates():
    # For t=3^a 5^b 11^c, each exponent is positive and (2e+1)*3*3<=497,
    # hence each e<=27. The 3-adic obstruction restricts a to 1 or 2.
    for a in (1, 2):
        for b in range(1, 28):
            for c in range(1, 28):
                if (2*a+1)*(2*b+1)*(2*c+1) > 497:
                    continue
                t = 3**a * 5**b * 11**c
                if (t*t + 495) % W == 0:
                    yield t


def base_coefficients():
    # For two extra primes, exponent pairs other than (1,1) and (1,2)
    # use at least 3*7 or 5*5 in addition to the minimum fixed-content 27.
    patterns = [(e,) for e in range(1, 9)] + [(1,1), (1,2)]
    rows = {es: [] for es in patterns}
    for a in (1,2):
        for b in range(1,28):
            for c in range(1,28):
                C = 3**a * 5**b * 11**c
                base = (2*a+1) * (2*b+1) * (2*c+1)
                for es in patterns:
                    if base * prod(2*e+1 for e in es)>497:
                        continue
                    # With two parameters the parameter of exponent one
                    # ranges over all units locally (take the other to be 1).
                    e = es[0]
                    if all(any((C*C*pow(x,2*e,q)+495)%q == 0
                               for x in range(1,q) if gcd(x,q)==1)
                           for q in (8,9,5,7,11,13)):
                        rows[es].append(C)
    return {es: sorted(cs) for es,cs in rows.items() if cs}


def base_cover(C, exponent, q, shifts, include_zero):
    residues = {((C * pow(u,exponent,q))**2 + 495) % q for u in range(0 if include_zero else 1,q)}
    assert set(shifts) == residues
    rows = []
    for residue, k in sorted(shifts.items()):
        d = q * gcd(W, k)
        assert gcd(q, W) == 1 and k % q == residue and 2*tau(d) > k+2
        assert C**2 + 495 - k > d*d  # all integer |u| >= 1
        rows.append((residue,k,d,2*tau(d)))
    return rows


if __name__ == '__main__':
    print('Full quadratic residues for +404/−364 modulo 64:',
          sorted({v%8 for v in range(16) if (4*v*v+20)%64 == 56}))
    cs = [60,120,180,240,300,360,480,540,600,960,1500]
    print('+360: permitted linear coefficients after v2(t)=2:',[c for c in cs if c%8==4])
    print('+495: t=1815u^4, residue/shift/divisor/lower:',
          base_cover(1815,4,17,{1:1,2:2,3:3},True))
    print('+495: t=1815u^5, 31∤u, residue/shift/divisor/lower:',
          base_cover(1815,5,31,{1:1,9:9,18:18},False))
    print('+495: t=1815·31^5 wheel remainder:',((1815*31**5)**2+495)%W)
    assert ((1815*31**5)**2+495)%W == 194040
    records=[]
    for t in smooth_candidates():
        witness=paired_witness(t*t+495)
        assert witness is not None
        k,d=witness
        assert (t*t+495-k)%d == 0 and t*t+495-k>d*d and 2*tau(d)>k+2
        records.append((t,k,d))
    assert len(records)==9
    print('+495: all smooth candidates (t, rejecting shift, divisor):', sorted(records))
    F = lambda p: 3600*p**4+360
    for q, table, keep in (
        (17, {2:2, 3:3, 4:4, 7:24}, {16}),
        (19, {3:3, 4:4, 5:5, 6:6, 8:8, 10:10, 15:72, 18:18}, {0,16}),
    ):
        assert {F(p)%q for p in range(q)} == set(table) | keep
        for residue,k in table.items():
            d=q*(432 if k==72 else gcd(W,k))
            assert k%q == residue and 2*tau(d)>k+2 and F(17)-k > d*d
    assert [x for x in range(17) if F(x)%17==16] == [1,4,13,16]
    assert [x for x in range(19) if F(x)%19==0] == [5,14]
    print('+360, 60p² branch: p mod 17 = 1,4,13,16 and p mod 19 = 5,14')
    rows = base_coefficients()
    assert {es:len(cs) for es,cs in rows.items()} == {
        (1,):33, (2,):6, (4,):2, (5,):4, (7,):1, (1,1):4, (1,2):1}
    for es,C in (((2,),5445),((4,),1815),((5,),1815)):
        rows[es].remove(C)
    assert sum(len(cs) for cs in rows.values()) == 48
    print('+495: all remaining prime-exponent patterns and coefficients:',rows)
    sample=675038
    n=sample**2-364
    assert n % W == 0
    assert sample == 18*37501+20 and 337529 == 9*37501+20
    assert tau(37501)==tau(337529)==2 and tau(n-36)==36
    assert n-2 == 2*239*401*617*3853
    print('−364 local survivor, ruled out at k=2:', (sample,n))
