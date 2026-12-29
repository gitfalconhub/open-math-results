"""Independent verification of one periodic truncated local model.

The object is neither a game nor a counterexample to Bacher's question.
The companion file holds 240-bit little-endian words, compressed for storage.
CaDiCaL found the assignment. Verification uses direct bit recurrences only.
"""
from base64 import b85decode
from pathlib import Path
from zlib import decompress

WIDTH = 240
ALL = (1 << WIDTH)-1
ODD = sum(1 << z for z in range(1, WIDTH, 2))
EVEN = ALL ^ ODD


def shift(bits, offset):
    """The value at z after shifting is the old value at z+offset mod 240."""
    offset %= WIDTH
    return ((bits >> offset) | (bits << (WIDTH-offset))) & ALL


def load():
    path = Path(__file__).with_name('label-six-13-3.txt')
    source = decompress(b85decode(path.read_bytes().strip()))
    keys = [(name, a, t) for a in range(14) for t in range(-4, 4)
            for name in 'edh' if t >= -3 or (a < 13 and name == 'e')]
    assert len(source) == 30*len(keys) == 9210
    return {key: int.from_bytes(source[30*j:30*j+30], 'little') for j, key in enumerate(keys)}


def bit(row, z):
    return (row >> (z % WIDTH)) & 1


def check():
    rows = load()
    def E(a, t):
        return rows['e', a, t]
    def D(a, t):
        return rows['d', a, t]
    def H(a, t):
        return rows['h', a, t]

    counts = [0]*7
    for a in range(13):
        for t in range(-3, 4):
            e, d, h = E(a,t), D(a,t), H(a,t)
            lag = shift(E(a,t-1), a)
            gate = (t+a//3) % 2
            assert e == ALL ^ (E(a+1,t) | shift(e | h, -1) | lag)
            assert d == ALL ^ (D(a+1,t) | shift(d, -1) | h)
            assert h == (ALL ^ (D(a+1,t) | H(a+1,t) | shift(h, -1) | e) if gate else 0)
            # The odd-row side conditions and the settled phase.
            m = a if a % 2 else a+1
            age = t-4 + m//3 + 2*((m-1)//6)
            if a % 2 and age >= -1:
                assert not (e & EVEN)
            if a % 2 and not gate and t-4+a//3 >= 2*((4-a)//6):
                assert d == ODD
            if age < 0:
                continue
            if a%2:
                assert (e,d,h) == (ODD,ODD,0)
                continue
            assert not (ODD & (e|d|h))
            assert d|h == EVEN
            assert (e ^ lag) & EVEN == EVEN
            assert h == (EVEN ^ e if gate else 0)
            scale = 1+a//2
            if scale <= 6:
                for j in range(120):
                    pos = 120+j+(scale-1)*(t-4)
                    if pos % scale == 0:
                        counts[scale] += 1
                        assert bit(e, 2*j) == int((t+pos//scale)%2 == 0)
    # The first label is prescribed on the terminal odd slice just before settlement.
    for j in range(120):
        assert bit(E(0,3), 2*j) == j%2
        counts[1] += 1
    assert min(counts[1:]) > 0
    print("Direct recurrence and sign checks passed on 21,840 cells.")
    print("Numbers of imposed inputs by scale", counts[1:])
    for t in (0,2,3):
        bits = [bit(E(0,t), 2*j) for j in range(120)]
        if t == 3:
            assert bits == [j%2 for j in range(120)]
        elif t == 2:
            assert all(not bits[j] for j in range(1,120,2))
            assert all(bits[j] for j in range(0,120,4))
        elif t == 0:
            assert all(not bits[j] for j in range(3,120,4))
        cost = sum(bits[j%120] != bits[(j+1)%120] for j in range(51,171))
        assert cost == {0:42, 2:98, 3:120}[t]
        print("time", t, "variation on 51..171", cost)
    d6 = []
    for j in range(120):
        pos = 120+j-25
        if pos%6 == 0 and bit(E(10,-1),2*j) != int((-1+pos//6)%2 == 0):
            d6.append(j)
    assert not d6
    def v(a, b):
        return sum(bit(E(0,0),2*j) != bit(E(0,0),2*j+2) for j in range(a,b))
    costs = (v(51,131),v(131,155),v(155,171))
    assert costs == (26,10,6)
    print("7/20 by segment", costs)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    check()
