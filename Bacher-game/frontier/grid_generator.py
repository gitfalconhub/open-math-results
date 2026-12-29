"""Rebuild the three bit tables in GridData.lean. No trust in the
generator is needed, as the proof checker recomputes every blocker.
"""
width, height = 640, 117


def rectangle(previous, two):
    rows = []
    for x in range(height):
        row = 0
        for y in range(width):
            blocked = (
                (0 < y <= x and rows[x-y] >> y & 1)
                or (0 < x <= y and row >> (y-x) & 1)
                or (x >= 1 and rows[x-1] >> y & 1)
                or (y >= 1 and row >> (y-1) & 1)
                or (two and x >= 2 and rows[x-2] >> y & 1)
                or (two and y >= 2 and row >> (y-2) & 1)
                or (previous is not None and previous[x] >> y & 1)
            )
            if not blocked:
                row |= 1 << y
        rows.append(row)
    return rows


one = rectangle(None, False)
pair = rectangle(one, False)
seed = rectangle(pair, True)
for name, table in zip(("table1", "table11", "table12"), (one, pair, seed)):
    t = sum(r << (width*i) for i, r in enumerate(table))
    print(f"def {name} : Nat := {hex(t)}\n")
