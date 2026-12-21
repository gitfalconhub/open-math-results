"""Independent direct enumeration under the game rules, retaining multiplicities."""
from functools import lru_cache


def options(position):
    for i, large in enumerate(position):
        for small in position[:i]:
            others=list(position)
            others.pop(i)
            if large > small:
                others.append(large-small)
            yield tuple(sorted(others))


@lru_cache(None)
def losing(position):
    return not any(losing(target) for target in options(position))


def predicted(a,b):
    if a%2==1 and b%2==1:
        return True
    if a%2 != b%2:
        return False
    return losing(tuple(sorted((a,b))))


if __name__=='__main__':
    for a in range(1,101):
        for b in range(a,101):
            assert predicted(a,b) == losing((1,a,b))
    print('5,050 triples verified for 1 ≤ a ≤ b ≤ 100')
    for s,q in [((1,2,72,144),(1,2,72,143)),((1,2,128,256),(1,2,128,255))]:
        assert {t for t in options(s) if losing(t)} == {q}
        print(s,'has unique winning option',q)
