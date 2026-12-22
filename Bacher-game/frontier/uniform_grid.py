"""All scales k>0 of the starting pair {3k,10k}.
Enumerate recurrent row states with no assumptions on their initial values.
"""
from math import lcm

from check_grid import ROWS, prime_divisors


def canonical(bits):
    size = len(bits)
    for p in prime_divisors(size):
        while size % p == 0 and bits == bits[:size//p]*p:
            size //= p
            bits = bits[:size]
    return min(bits[i:]+bits[:i] for i in range(size))


def analyze(a, b, mask):
    # State bit i is V(q-1-i). Starting at phase 0, advance one full
    # period of the lower mask C. Record the block of emitted symbols.
    nodes = 1 << b
    exits, labels = [], []
    for s in range(nodes):
        bits = []
        for c in mask:
            v = '1' if c == '0' and not (s & (1 << (a-1) | 1 << (b-1))) else '0'
            s = ((s << 1) | int(v)) % nodes
            bits.append(v)
        exits.append(s)
        labels.append(''.join(bits))
    # Peeling the finite directed graph leaves exactly its cyclic states.
    core = set(range(nodes))
    distance = 0
    while True:
        smaller = {exits[i] for i in core}
        if core == smaller:
            break
        core = smaller
        distance += 1
    outputs = set()
    while core:
        i = next(iter(core))
        bits = []
        while i in core:
            bits.append(labels[i])
            core.remove(i)
            i = exits[i]
        outputs.add(canonical(''.join(bits)))
    return distance, outputs


def check():
    # Before the first triple, pair(k,kq+r) is alternating from q>=1.
    masks = {'01':1}
    for a,b in ROWS:
        new = {}
        assert len(masks)<=100 and max(map(len,masks))<=500
        for mask, q0 in sorted(masks.items()):
            wait, outputs = analyze(a,b,mask)
            start = max(q0,b+1)+len(mask)-1+wait*len(mask)
            print(f'{a:>2} {b:>2} <- {len(mask):>3} bits, wait {wait:>2} blocks, '
                  f'then {sorted(map(len,outputs))} by q={start}')
            for v in outputs:
                new[v] = max(new.get(v,0), start)
        masks = new
        print('  words', sorted(masks))
    print('common normalized period',lcm(60,*map(len,masks)), 'from q',max(masks.values()))


if __name__ == '__main__':
    check()
