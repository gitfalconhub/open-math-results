"""Replay each residue-sieve survivor with an order reversed from search.py."""
import sys
import json
from math import isqrt
from pathlib import Path

paths=[Path(x) for x in sys.argv[1:]]
parts=[json.loads(path.read_text()) for path in paths]
expected={t for chunk in parts for t in chunk['finalists']}
left=set()
count=0
last=-1
for line in sys.stdin:
    t=int(line)
    assert t>last
    last=t
    count+=1
    n=442720643463713815200*(2*t+1)
    for k in (9,8,6,5,4,3,2,1):
        q,r=divmod(n-k,k)
        assert r==0 and q%2==1
        if isqrt(q)**2!=q and pow(2,q,q)!=2:
            break
    else:
        left.add(t)
assert sum(chunk['residue_sieve_survivors'] for chunk in parts)==count
assert expected==left
print(json.dumps({'sieve_survivors':count,'matched_finalists':len(left)},indent=2))
