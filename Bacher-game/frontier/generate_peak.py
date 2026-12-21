"""Untrusted proposals for the residue z=5+6n and the seed {6,36}."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path

seen=set()
@lru_cache(None)
def losing(s):
    seen.add(s)
    outcomes=[]
    for i,j in combinations(range(len(s)),2):
        t=list(s);t[j]-=t[i]
        outcomes.append(losing(tuple(sorted(n for n in t if n))))
    return not any(outcomes)

def game(*s):
    return losing(tuple(sorted(s)))

def main():
    assert game(5,6) and game(5,36)
    rows=[[n%2==0 for n in range(64)], [n%2==1 for n in range(64)]]
    for j in range(2,7):
        r=[game(6,j*6,5+6*n) for n in range(j)]
        for n in range(j,64):
            r.append(not (rows[-1][n] or r[n-1] or r[n-j]))
        rows.append(r)
    used=0;wins=0
    for s in seen:
        z,y,x=tuple(reversed(s))+(0,)*(3-len(s))
        i=(z*37+y)*7+x
        used |= 1<<i
        if losing(s):wins |= 1<<i
    data="""import SixSmall
namespace BCert.SixPeak
-- Generated data. The Lean checker verifies each used entry from legal moves.
def used : ℕ := """+hex(used)+"\n"+"def wins : ℕ := "+hex(wins)+"\n"
    data+="def coeff : ℕ → ℕ\n"
    for j,r in enumerate(rows):
        n=sum(y<<i for i,y in enumerate(r))
        data+=f"  | {j} => {hex(n)}\n"
    data+="  | _ => 0\nend BCert.SixPeak\n"
    Path(__file__).with_name('PeakData.lean').write_text(data)
    print(len(seen),'distinct reachable small positions,',bin(wins).count('1'),'losing')

if __name__=='__main__': main()
