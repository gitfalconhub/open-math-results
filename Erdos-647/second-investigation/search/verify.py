"""Pure-Python checker for exact prime factors and earliest failing shifts."""
import json
from math import gcd, prod
from pathlib import Path
from functools import lru_cache
from collections import Counter

HERE=Path(__file__).resolve().parent


def verify(data):
    nodes=data['lucas']
    @lru_cache(None)
    def prime(p):
        if p==2:
            return True
        if p<3 or p%2==0:
            return False
        node=nodes[str(p)]
        pf=node['p_minus_1']
        if len({q for q,_ in pf})!=len(pf): return False
        if not all(1<q<p and e>0 and prime(q) for q,e in pf): return False
        if prod(q**e for q,e in pf)!=p-1: return False
        a=node['a']
        return pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,_ in pf)

    parts = data['parts']
    W=442720643463713815200
    to_check=[]
    for i, part in enumerate(parts):
        assert part['wheel']==W and part['shifts']==[1,2,3,4,5,6,8,9]
        if i: assert parts[i-1]['first']+parts[i-1]['count']==part['first']
        assert len(part['finalists'])+sum(part['fermat_rejections'].values())==part['residue_sieve_survivors']
        assert all(part['first']<=t<part['first']+part['count'] for t in part['finalists'])
        to_check.extend(part['finalists'])
    assert sorted(to_check)==sorted({r['t'] for r in data['cases']})
    histogram=Counter()
    for row in data['cases']:
        n=row['n']
        assert n==W*(2*row['t']+1)
        assert len(row['prefix'])==row['first_violation']
        for k,entry in enumerate(row['prefix'],1):
            assert entry['k']==k
            f=entry['factors']
            assert len({p for p,e in f})==len(f)
            assert all(isinstance(e,int) and e>0 and prime(p) for p,e in f)
            assert prod(p**e for p,e in f)==n-k
            tau=prod(e+1 for p,e in f)
            assert entry['tau']==tau
            assert (tau>k+2) == (k==row['first_violation'])
        histogram[row['first_violation']]+=1
    greatest=max(histogram,default=0)
    return {'indices':sum(r['count'] for r in parts),'sieve_survivors':sum(r['residue_sieve_survivors'] for r in parts),
      'factorized_finalists':len(to_check),'first_violation_finalists':dict(sorted(histogram.items())),
      'prime_certificates':len(nodes),'deepest_finalists':[r['n'] for r in data['cases'] if r['first_violation']==greatest],
      'deepest_prefix_across_population':greatest-1 if greatest>9 else None,'unresolved':0}


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without Python -O')
    print(json.dumps(verify(json.loads((HERE/'certificates.json').read_text())),indent=2))
