"""Direct verification via exponent tables of GF(q^4)."""

import json
from itertools import combinations
from math import gcd


def fields(d):
    q = 1 << d
    r = q**4
    mask = r - 1
    for a in range(3, min(r, 20000), 2):
        delta = r + a
        table = []
        x = 1
        for k in range(r - 1):
            table.append(x)
            x = x << 1
            if x >= r:
                x ^= delta
            if x == 1:
                break
        if len(table) == mask:
            return delta, table
    raise ValueError("no primitive polynomial in list")


def build(d):
    q = 1 << d
    poly, b = fields(d)
    n = (q - 1) * (q * q + 1)
    h = q + 1
    if gcd(n, h) != 1 or len(b) != n * h:
        raise ValueError
    el = [b[h * i] for i in range(n)]

    def tr(i):
        t = i % n
        return el[t] ^ el[q * t % n] ^ el[q * q * t % n] ^ el[q * q * q * t % n]

    logs = {x: j for j, x in enumerate(b)}

    def normtr(t):
        relative = el[t] ^ el[q * q * t % n]
        if relative == 0:
            return 0
        return b[(q + 1) * logs[relative] % len(b)]

    D = {k for k in range(n) if tr(k) == 1}
    E = set()
    for k in range(n):
        value = normtr(k)
        if value != tr(k * h):
            raise ValueError("trace-norm identity")
        if value == 1:
            E.add(k)
    if len(D) != q * q or len(E) != q * q:
        raise ValueError("degrees")
    return n, poly, D, E


def translates(n, D):
    first = sum(1 << x for x in D)
    both = first | (first << n)
    M = (1 << n) - 1
    return [(both >> i) & M for i in range(n)]


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m -= b


def proof(d):
    q = 1 << d
    n, poly, D, E = build(d)
    summary = {"q": q, "n": n, "poly": poly, "inter": len(D & E)}
    C = translates(n, D)
    B = translates(n, E)
    for layer in [C, B]:
        for i in range(1, n):
            common = layer[0] & layer[i]
            if any((layer[k] & common).bit_count() > 2 for k in range(i + 1, n)):
                raise RuntimeError("K33")
    for i in range(n):
        if C[i * q * q % n] >> i & 1:
            raise RuntimeError("loop")
        if any(not (C[j * q * q % n] >> i & 1) for j in bits(C[i * q * q % n])):
            raise RuntimeError("asymmetry")
    records = 0
    for i in range(1, (n + 1) // 2):
        common = C[0] & C[i]
        index = set()
        for k, v in enumerate(B):
            part = v & common
            if part.bit_count() < 4:
                continue
            for four in combinations(bits(part), 4):
                if four in index:
                    raise RuntimeError(("K44", i, k, four))
                index.add(four)
        records += len(index)
    summary["quartets"] = records
    r = 1 if q == 2 else (n + 1) // 4 + 1
    total = sum(row.bit_count() for row in C)
    extra = sum(row.bit_count() for row in B[:r])
    if total != n * q * q or extra != r * q * q:
        raise RuntimeError("edge count")
    summary.update(
        vertices=n + r,
        edges=total // 2 + extra,
        with_matching=total // 2 + extra + r // 2,
    )
    return summary


if __name__ == "__main__":
    for d in range(1, 5):
        print(json.dumps(proof(d)), flush=True)
