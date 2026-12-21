"""Generate Lucas certificates after splitting the finalists with FLINT."""
import json
from math import gcd, prod
from pathlib import Path
import sys

from search import HERE, W
sys.path.insert(0, str(HERE/'deps'))
from flint import fmpz


def factor(n):
    return [(int(p),int(e)) for p,e in fmpz(n).factor()]


def lucas_tree(p, tree):
    if p == 2 or str(p) in tree:
        return
    factors = factor(p-1)
    for r,_ in factors:
        lucas_tree(r, tree)
    for a in range(2,p):
        if pow(a,p-1,p) == 1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,_ in factors):
            tree[str(p)] = {'a':a, 'p_minus_1':factors}
            break
    else:
        raise ValueError(f'FLINT factor {p} could not be proved prime')


def main(part_names):
    parts = sorted((json.loads(Path(p).read_text()) for p in part_names),key=lambda r:r['first'])
    if not parts or any(a['first']+a['count'] != b['first'] for a,b in zip(parts,parts[1:])):
        raise ValueError('Input chunks must be adjacent')
    prime_tree = {}
    rows = []
    for part in parts:
        for t in part['finalists']:
            n = W*(2*t+1)
            prefix = []
            for k in range(1,1001):
                factors = factor(n-k)
                for p,_ in factors:
                    lucas_tree(p,prime_tree)
                tau = prod(e+1 for _,e in factors)
                prefix.append({'k':k,'factors':factors,'tau':tau})
                if tau > k+2:
                    break
            else:
                raise ValueError(f'Important: live candidate for at least 1000 shifts: {n}')
            rows.append({'t':t,'n':n,'first_violation':k,'prefix':prefix})
            print(t,n,k,flush=True)
    result={'parts':parts,'cases':rows,'lucas':prime_tree}
    (HERE/'certificates.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    main(sys.argv[1:])
