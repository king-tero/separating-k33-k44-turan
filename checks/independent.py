"""Exhaustive mixed-column search in two-dimensional coordinates."""

import collections
import itertools
import json


def run(m, poly):
    q = 1 << m
    n = q * q

    def mul(a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & n:
                a ^= poly
        return z

    M = [[mul(a, b) for b in range(n)] for a in range(n)]

    def pw(a, k):
        z = 1
        while k:
            if k & 1:
                z = M[z][a]
            a = M[a][a]
            k >>= 1
        return z

    K = [a for a in range(n) if pw(a, q) == a]
    th = next(a for a in range(n) if a ^ pw(a, q) == 1)
    coords = {a ^ M[b][th]: (a, b) for a in K for b in K}

    def trk(a):
        z = 0
        for _ in range(m):
            z ^= a
            a = M[a][a]
        return z

    delta = next(a for a in K if trk(a) == 1)

    def Q(x, y):
        a, b = coords[x]
        c, d = coords[y]
        return M[a][d] ^ M[b][c] ^ M[b][d] ^ M[a][a] ^ M[delta][M[d][d]]

    rows = [(x, y) for x in range(n) for y in range(n) if (x or y) and Q(x, y) == 0]

    def B(a, x):
        z = M[a[0]][x[1]] ^ M[a[1]][x[0]]
        return z ^ pw(z, q)

    forms = []
    seen = set()
    U = [a for a in range(1, n) if pw(a, q + 1) == 1]
    for a in range(n):
        for b in range(n):
            if not (a or b) or (a, b) in seen:
                continue
            forms.append((a, b))
            seen.update((M[t][a], M[t][b]) for t in U)
    masks = []
    for a, b in forms:
        masks.append(
            sum(
                1 << i
                for i, (x, y) in enumerate(rows)
                if pw(M[a][x] ^ M[b][y], q + 1) == 1
            )
        )
    core = [sum(1 << i for i, x in enumerate(rows) if B(a, x) == 1) for a in rows]
    hist = collections.Counter()
    if len(rows) != (q - 1) * (q * q + 1) or len(rows) != len(forms):
        raise RuntimeError("size")
    for i, col in enumerate(core):
        if col >> i & 1:
            raise RuntimeError("loop")
        if any((col >> j & 1) != (core[j] >> i & 1) for j in range(i)):
            raise RuntimeError("asymmetry")
    for layer in [core, masks]:
        if any(col.bit_count() != q * q for col in layer):
            raise RuntimeError("degrees")
        for i, j, k in itertools.combinations(range(len(layer)), 3):
            if (layer[i] & layer[j] & layer[k]).bit_count() > 2:
                raise RuntimeError("K33")
    for i, a in enumerate(core):
        for j in range(i):
            s = a & core[j]
            hist[s.bit_count()] += 1
            hits = {}
            for k, mask in enumerate(masks):
                t = s & mask
                if t.bit_count() < 4:
                    continue
                ids = [v for v in range(len(rows)) if (t >> v) & 1]
                for subset in itertools.combinations(ids, 4):
                    if subset in hits:
                        raise RuntimeError(("K44", q, i, j, hits[subset], k, subset))
                    hits[subset] = k
    return {
        "q": q,
        "rows": len(rows),
        "forms": len(forms),
        "common_core_hist": dict(hist),
        "mixed_K44": False,
        "added_degree": dict(collections.Counter(x.bit_count() for x in masks)),
        "core_degree": dict(collections.Counter(x.bit_count() for x in core)),
    }


if __name__ == "__main__":
    for m, p in [(1, 7), (2, 19), (3, 67)]:
        print(json.dumps(run(m, p)), flush=True)
