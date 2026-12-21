"""Independent finite checks of the periodic rows and the sharp example.

No generated masks or Lean data are read. A state is the last k bits.
Its update also depends on the phase of the previous row.
"""
from itertools import product
from math import lcm


def fourth_words():
    words=set()
    for q,x,y,a,b,c,r,s,t,u in product([0,1],repeat=10):
        two=[x,y]
        three=[a,b,c]
        four=[r,s,t,u]
        for n in range(2,38):
            two.append((q ^ (n%2)) and not two[n-2])
        for n in range(3,38):
            three.append(not (two[n] or three[n-1] or three[n-3]))
        for n in range(4,38):
            four.append(not (three[n] or four[n-1] or four[n-4]))
        # A coarser check on arbitrary low states. The Lean proof
        # certifies the fourth-row result directly for every high index.
        assert four[13:30]==four[21:38]
        words.add(tuple(four[13:21]))
    return words


def successors(inputs,k):
    outcomes=set()
    longest=0
    for child in inputs:
        for init in product([0,1],repeat=k):
            row=list(init)
            seen={}
            while True:
                i=len(row)
                state=tuple(row[-k:]),i%len(child)
                start=seen.get(state)
                if start is not None:
                    break
                seen[state]=i
                row.append(not (child[i%len(child)] or row[-1] or row[-k]))
            assert row[i-k:i]==row[start-k:start]
            longest=max(longest,start)
            word=row[start:i]
            size=next(j for j in range(1,len(word)+1) if word[j:]+word[:j]==word)
            for offset in range(size):
                outcomes.add(tuple((word+word)[offset:offset+size]))
    return longest,outcomes


def direct():
    # All labelled positions within [0,6] x [0,36] x [0,1733].
    # Zero denotes an absent heap. Empty positions are never queried.
    cap=1733
    pile=[[[False]*(cap+1) for _ in range(37)] for _ in range(7)]
    for x in range(7):
        for y in range(37):
            for z in range(cap+1):
                if not x+y+z: continue
                ans=True
                if x and y:
                    if x>=y: ans &= not pile[x-y][y][z]
                    if y>=x: ans &= not pile[x][y-x][z]
                if x and z:
                    if x>=z: ans &= not pile[x-z][y][z]
                    if z>=x: ans &= not pile[x][y][z-x]
                if y and z:
                    if y>=z: ans &= not pile[x][y-z][z]
                    if z>=y: ans &= not pile[x][y][z-y]
                pile[x][y][z]=ans
    def full(z):
        return (pile[6][36][0] and pile[6][0][z] and
                pile[0][36][z] and pile[6][36][z])
    assert [full(z) for z in (5,581,1157,1733)]==[True,False,True,False]
    assert all(full(z)==full(z-1152) for z in range(1152+119,cap+1))
    assert full(118)!=full(118+1152)
    print('Seed 6,36. Direct outcomes at 5, 581, 1157, 1733 are P, fail, P, fail.')
    print('Last observed disagreement at lag 1152 is at 118 (finite check).')


if __name__=='__main__':
    four=fourth_words()
    t5,five=successors(four,5)
    t6,six=successors(five,6)
    print('Distinct phases in rows four, five and six',len(four),len(five),len(six))
    print('Iteration bounds in rows five and six',t5,t6)
    print('Sixth row periods', sorted(set(map(len,six))))
    assert t5<=32 and t6<=40
    assert lcm(*map(len,five))==16
    assert lcm(*map(len,six))==192
    direct()
