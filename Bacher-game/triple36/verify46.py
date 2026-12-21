"""Tiny independent checks for Bacher's e=6 counterexample."""
from functools import lru_cache

def check(test):
    if not test:
        raise RuntimeError('certificate check failed')

def complete(row, child, j, stop):
    check(len(row)==j)
    for n in range(j,stop):
        row.append(not (child[n] or row[n-1] or row[n-j]))

@lru_cache(None)
def losing(s):
    for i in range(len(s)):
        for j in range(i+1,len(s)):
            t=list(s)
            t[j]-=t[i]
            if losing(tuple(sorted(x for x in t if x))):
                return False
    return True

def game(*s):
    return losing(tuple(sorted(s)))

def six():
    triple={}
    fresh={}
    check(game(3,18))
    for r in (1,2,3):
        q=[game(3,r+3*(n%2)) for n in range(80)]
        big=[game(18,r+3*(n%12)) for n in range(80)]
        rows=[q]
        for j in range(1,7):
            row=[game(3,3*j,r+3*n) for n in range(j)]
            complete(row,rows[-1],j,80)
            rows.append(row)
        for row in rows+[big]:
            check(row[26:32]==row[74:80])
        for n in range(80):
            z=r+3*n
            triple[z]=rows[-1][n]
            fresh[z]=q[n] and big[n] and triple[z]
        print('e=6: residue',r,'mod 3 matches at quotient windows 26..31 and 74..79')
    for name,word in (('triple',triple),('fresh',fresh)):
        tail={z%144 for z in range(79,223) if word[z]}
        check(not any(all((x+k)%144 in tail for x in tail) for k in range(1,144)))
        changes=[z for z in range(1,79) if word[z]!=(z%144 in tail)]
        check(not word[89] and word[161])
        print(name,'least eventual period 144, periodic from',max(changes)+1)
        print('tail residues',sorted(tail))
        print('early exceptions',changes)
    check(game(3,89) and game(18,89) and game(3,161) and game(18,161))

if __name__=='__main__':
    six()
