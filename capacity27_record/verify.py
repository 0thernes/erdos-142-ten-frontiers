#!/usr/bin/env python3
"""
Exact-rational checks for the finite inputs to the conditional cap-set target
C_4 > 2.2297157343 (Alexander Stephen Donahue, ORCID 0009-0006-8168-9648, 15 December 2026).

Uses ONLY the Python standard library (fractions.Fraction, decimal.Decimal, math, collections, itertools).
Zero external dependencies. Includes negative tamper controls.
"""

from collections import Counter, defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, prod
import sys

getcontext().prec = 80

WIDTH = (2, 2, 2, 2)
SIZE = (0, 1, 1, 1, 2)
M_DIM = 4

MASKS_625 = (5, 40, 1, 1, 40, 8, 256, 192, 8, 320, 6, 1, 1, 384, 8, 8, 256, 192, 8, 8, 3, 384, 192, 192, 320, 6, 1, 16, 1, 64, 5, 8, 2560, 1536, 2560, 8, 1, 64, 64, 64, 5, 1, 64, 64, 1024, 64, 64, 3072, 64, 0, 5, 1, 16, 1, 48, 5, 1, 2560, 1, 8, 8, 64, 64, 64, 2560, 5, 64, 64, 64, 8, 64, 64, 64, 64, 0, 3, 16, 1, 1, 64, 6, 3072, 8, 8, 2560, 8, 64, 1, 1, 64, 6, 64, 1, 1, 1024, 512, 2560, 64, 1536, 0, 5, 8, 8, 8, 40, 1536, 1536, 1536, 3072, 0, 0, 1536, 1536, 3072, 0, 3072, 3072, 2560, 2560, 0, 3072, 0, 0, 0, 0, 5, 48, 1, 1, 24, 6, 8, 512, 384, 128, 8, 8, 64, 384, 8, 8, 192, 1, 1, 8, 6, 512, 384, 512, 0, 5, 1, 32, 1, 48, 1, 512, 8, 8, 0, 5, 512, 8, 8, 0, 8, 8, 0, 512, 0, 64, 0, 0, 0, 0, 5, 1, 1, 32, 64, 0, 0, 512, 8, 0, 3, 512, 0, 8, 0, 8, 1, 512, 1, 0, 1, 0, 0, 0, 0, 5, 1, 1, 64, 48, 1, 0, 512, 64, 0, 3, 0, 512, 64, 0, 3, 64, 512, 0, 0, 64, 0, 0, 0, 0, 48, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 24, 1, 24, 8, 192, 8, 256, 8, 8, 192, 8, 256, 8, 5, 1, 192, 1, 128, 5, 192, 512, 512, 0, 6, 32, 1, 1, 24, 2, 512, 0, 512, 0, 6, 512, 0, 512, 0, 512, 512, 64, 8, 0, 0, 0, 0, 0, 0, 6, 32, 1, 1, 64, 6, 512, 1, 1, 0, 6, 512, 1, 1, 0, 512, 512, 8, 8, 0, 512, 0, 0, 0, 0, 5, 1, 1, 64, 24, 2, 8, 512, 0, 0, 3, 0, 512, 0, 0, 6, 8, 8, 64, 0, 0, 0, 0, 0, 0, 16, 0, 512, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 1, 48, 24, 3, 192, 256, 8, 128, 8, 192, 256, 8, 8, 8, 1, 1, 384, 8, 3, 512, 512, 192, 0, 6, 32, 1, 1, 48, 4, 8, 64, 512, 0, 6, 8, 64, 512, 0, 512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 6, 32, 1, 1, 64, 64, 8, 8, 512, 0, 6, 8, 8, 0, 0, 512, 1, 1, 512, 0, 512, 0, 0, 0, 0, 3, 1, 32, 1, 48, 4, 64, 8, 0, 0, 5, 64, 8, 8, 0, 8, 0, 512, 8, 0, 0, 0, 0, 0, 0, 6, 0, 512, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 48, 1, 48, 5, 1, 64, 256, 0, 8, 0, 0, 0, 0, 8, 0, 0, 0, 0, 320, 0, 0, 0, 0, 6, 64, 1, 64, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)

PARTS_189 = ((), (10, 10), (10, 7, 3), (10, 6, 4), (10, 6, 3, 1), (10, 3, 3, 3, 1), (10, 3, 1, 1, 1, 1, 1, 1, 1), (10, 2, 2, 1, 1, 1, 1, 1, 1), (10, 2, 1, 1, 1, 1, 1, 1, 1, 1), (9, 7, 4), (9, 7, 3, 1), (9, 6, 4, 1), (9, 6, 3), (9, 5, 2, 1, 1), (9, 5, 1, 1, 1, 1, 1), (9, 4, 4, 1, 1), (9, 4, 3, 1, 1, 1), (9, 4, 1, 1, 1, 1, 1, 1, 1), (9, 3, 3, 3, 1, 1), (9, 3, 3, 2, 1, 1, 1), (9, 3, 2, 2, 2), (9, 3, 2, 1, 1, 1, 1, 1), (9, 3, 1, 1, 1, 1, 1, 1, 1, 1), (9, 2, 2, 2, 2, 1), (9, 2, 2, 2, 1, 1, 1, 1, 1), (9, 2, 2, 1, 1, 1, 1, 1, 1, 1), (9, 2, 1, 1, 1, 1, 1, 1), (8, 8), (8, 8, 2, 2), (8, 7, 2, 1), (8, 7, 1), (8, 6, 2), (8, 6, 1, 1), (8, 5, 3, 2, 1, 1), (8, 5, 3, 1, 1, 1, 1), (8, 5, 2, 1, 1, 1), (8, 5, 1, 1, 1), (8, 4, 3, 1, 1), (8, 4, 2, 2, 1), (8, 4, 2, 1, 1, 1, 1), (8, 4, 1, 1, 1, 1), (8, 3, 3, 2, 2, 1), (8, 3, 3, 2, 1), (8, 3, 2, 2, 2, 1, 1), (8, 3, 2, 2, 1, 1), (8, 3, 2, 1, 1, 1, 1, 1, 1), (8, 3, 1, 1, 1, 1, 1, 1), (8, 2, 2, 2, 2), (8, 2, 2, 2, 1, 1, 1), (8, 2, 2, 1, 1, 1, 1, 1), (8, 2, 1, 1, 1, 1, 1, 1, 1), (7, 7, 2), (7, 7, 1, 1), (7, 6, 2, 1), (7, 6, 1), (7, 5, 5, 2, 1), (7, 5, 4, 3, 1), (7, 5, 3, 1, 1), (7, 5, 2, 2, 1, 1, 1), (7, 5, 2, 1, 1, 1, 1, 1), (7, 5, 1, 1, 1, 1), (7, 4, 4, 2, 1, 1, 1), (7, 4, 4, 1, 1, 1), (7, 4, 3, 3, 1, 1, 1), (7, 4, 3, 2, 2), (7, 4, 3, 1, 1, 1, 1, 1, 1), (7, 4, 2, 2, 2, 1, 1), (7, 4, 2, 2, 1, 1), (7, 4, 2, 1, 1), (7, 4, 1, 1, 1, 1, 1, 1), (7, 3, 3, 3, 2), (7, 3, 3, 2, 2, 1, 1, 1), (7, 3, 3, 2, 1, 1), (7, 3, 2, 2, 2, 1), (7, 3, 2, 2, 1, 1, 1, 1), (7, 3, 2, 1, 1, 1, 1), (7, 3, 1, 1, 1), (7, 2, 2, 2, 2, 1, 1, 1, 1), (7, 2, 2, 2, 1), (7, 2, 2, 1, 1, 1), (7, 2, 1, 1, 1, 1, 1), (6, 6), (6, 6, 4, 4), (6, 6, 2, 2), (6, 6, 2, 2, 2, 2), (6, 5, 5, 3, 1), (6, 5, 4, 2, 2, 1), (6, 5, 4, 1, 1), (6, 5, 3, 3, 2, 1), (6, 5, 3, 2, 1), (6, 5, 3, 1, 1, 1, 1, 1), (6, 5, 2, 2, 2), (6, 5, 2, 2, 1, 1), (6, 5, 2, 1, 1, 1, 1), (6, 5, 1, 1, 1, 1, 1, 1, 1), (6, 4, 4, 4, 1), (6, 4, 4, 3, 2), (6, 4, 4, 2, 1, 1), (6, 4, 3, 3, 3), (6, 4, 3, 3, 1, 1), (6, 4, 3, 2, 2, 1, 1, 1), (6, 4, 3, 1, 1, 1, 1), (6, 4, 2, 2, 2, 1), (6, 4, 2, 2, 1, 1, 1), (6, 4, 2, 1, 1, 1, 1, 1), (6, 4, 1, 1, 1), (6, 3, 3, 3, 1, 1, 1), (6, 3, 3, 2, 2), (6, 3, 3, 2, 1, 1, 1, 1, 1), (6, 3, 2, 2, 2, 1, 1, 1), (6, 3, 2, 2, 1), (6, 3, 2, 1, 1, 1), (6, 3, 1, 1, 1, 1, 1), (6, 2, 2, 2, 2, 1, 1), (6, 2, 2, 2, 1, 1, 1, 1), (6, 2, 2, 1, 1), (6, 2, 1, 1, 1, 1), (5, 5, 5, 2, 1, 1), (5, 5, 4, 4, 1), (5, 5, 4, 3, 1, 1), (5, 5, 4, 2, 2), (5, 5, 4, 1, 1, 1, 1), (5, 5, 3, 3, 2), (5, 5, 3, 2, 1, 1, 1), (5, 5, 3, 1, 1, 1), (5, 5, 2, 2, 2, 1), (5, 5, 2, 2, 1), (5, 5, 2, 1, 1, 1, 1, 1, 1), (5, 5, 1, 1, 1, 1, 1, 1), (5, 4, 4, 4, 2), (5, 4, 4, 4, 1, 1), (5, 4, 4, 3, 3, 1), (5, 4, 4, 3, 2, 1, 1), (5, 4, 4, 2, 1), (5, 4, 4, 1, 1, 1, 1, 1, 1), (5, 4, 3, 3, 3, 1, 1), (5, 4, 3, 3, 1), (5, 4, 3, 2, 2, 1), (5, 4, 3, 1, 1, 1, 1, 1), (5, 4, 2, 2, 2), (5, 4, 2, 2, 1, 1, 1, 1), (5, 4, 2, 1, 1, 1), (5, 4, 1, 1, 1, 1, 1), (5, 3, 3, 3, 2, 1), (5, 3, 3, 3, 1, 1, 1, 1, 1), (5, 3, 3, 2, 2, 1, 1), (5, 3, 3, 2, 1, 1, 1, 1), (5, 3, 2, 2, 2, 1, 1, 1, 1), (5, 3, 2, 2, 1, 1, 1), (5, 3, 2, 1, 1), (5, 3, 1, 1, 1, 1), (5, 2, 2, 2, 2, 1, 1, 1), (5, 2, 2, 2, 1, 1), (5, 2, 2, 1, 1, 1, 1), (5, 2, 1, 1, 1), (4, 4), (4, 4, 4, 4), (4, 4, 4, 4, 2, 2), (4, 4, 2, 2), (4, 4, 2, 2, 2, 2), (4, 4, 2, 2, 2, 2, 2, 2), (4, 3, 3, 3, 2, 2, 1, 1, 1), (4, 3, 3, 2, 2, 2, 2, 1, 1), (4, 3, 3, 2, 2, 2, 1, 1, 1, 1), (4, 3, 2, 2, 2, 2, 2, 1), (4, 3, 2, 2, 2, 2, 1), (4, 3, 2, 1), (4, 3, 1), (4, 2, 2), (4, 2, 2, 2, 2, 2, 2), (4, 2, 2, 2, 2, 2, 1, 1), (4, 2, 1, 1), (3, 3, 3, 3, 2, 2, 2, 1, 1), (3, 3, 3, 3, 2, 2, 1, 1, 1, 1), (3, 3, 3, 2, 2, 2, 2, 1, 1, 1), (3, 3, 3, 2, 2, 2, 1, 1, 1), (3, 3, 2), (3, 3, 2, 2, 2, 2, 2), (3, 3, 2, 2, 2, 2, 1, 1), (3, 3, 1, 1), (3, 2, 2, 2, 2, 2, 2, 1), (3, 2, 2, 2, 2, 2, 1), (3, 2, 2, 1), (3, 2, 1), (2, 2), (2, 2, 2, 2), (2, 2, 2, 2, 2, 2), (2, 2, 2, 2, 2, 2, 2, 2), (2, 2, 2, 2, 2, 2, 2, 2, 2, 2))

ETA = F(21880668589, 68719476736)
B_RAT = F(322033912, 10**9)

CLASSES = (
    (18,),
    (46, 78, 198, 170, 226),
    (156, 116, 180, 120, 216),
    (39, 135, 75, 139, 99),
    (29, 85, 57, 177, 209),
    (109, 173, 205, 229, 233),
)
SPECIAL = 236
S1_0 = (-8, -8, 10, -2, 16, 16)
S1_1 = (0, 6, 5, 1, 0, -6)
V1_0 = (-10, -12, 12, -1, 19, 23)
V1_L = (0, 6, 5, 1, 0, -6)
S2_0 = (0, 6, 2, 4, 0, -6)
S2_1 = (-8, -8, 2, 6, 16, 16)
V2_0 = (-9, 3, 9, -2, 4, -8)
V2_L = (-8, -8, 2, 6, 15, 16)

SEED_LU = """0    6c36000     4e000009c000000001b0          27000004e0000001b0
1    1008180     1000000200000000040           8000001000000040
2    201030      1000000200000000008           8000001000000008
3    100920      1000000200000000004           8000001000000004
4    40244       105800020b0000000001          b0080016010000000001
5    4020c       80c80010190000000001          190400032080000000001
6    80490       1000000200000000002           8000001000000002
7    40242       20980004130000000001          130100026020000000001
8    4020a       100d000201a0000000001         1a0800034100000000001"""

ROUNDS = (
    (F("2"), F("2007108941113/2000000000000"), F("10013908484039/10000000000000"), F("2011568116851/2000000000000"), F("10048903482441/10000000000000"), 16139716557, 19262596457, F("2229369141/1000000000"), [[415449959004, 655973406071], [363274807244, 592338820911]]),
    (F("2229369141/1000000000"), F("2509989050489/2500000000000"), F("5007814488999/5000000000000"), F("5035421865591/5000000000000"), F("2513745229219/2500000000000"), 16166444331, 19270375573, F("2229715237/1000000000"), [[415186690448, 655355904810], [363539056634, 592609482794]]),
    (F("2229715237/1000000000"), F("5019981255377/5000000000000"), F("2003126287623/2000000000000"), F("5035431232119/5000000000000"), F("502749480441/500000000000"), 16166482786, 19270386699, F("22297157343/10000000000"), [[415186298538, 655354995502], [363539426026, 592609854073]]),
)


def rises(p):
    for j, start in enumerate((0, 3, 6, 9)):
        if SIZE[p[j]] == WIDTH[j]:
            continue
        choices = (4,) if p[j] else (1, 2, 3)
        for off, entry in enumerate(choices):
            yield start + off, j, p[:j] + (entry,) + p[j + 1:]


def check_flag_table(masks=MASKS_625):
    profiles = [tuple((t // (5**j)) % 5 for j in range(4)) for t in range(625)]
    assert len(masks) == 625
    forward, reverse = defaultdict(list), defaultdict(list)
    mass = 0
    for p, mask in zip(profiles, masks):
        r = sum(SIZE[x] for x in p)
        free = [w - SIZE[x] for w, x in zip(WIDTH, p)]
        shear = sum(SIZE[x] * sum(free[j + 1:]) for j, x in enumerate(p))
        rem = mask
        for bit, j, q in rises(p):
            if rem & (1 << bit):
                rem -= (1 << bit)
                assert r <= M_DIM
                forward[p].append((j, q))
                reverse[q].append((j, p))
                mass += (2 ** (shear + r + sum(free[j + 1:]))) * prod(16 - (2**i) for i in range(r))
        assert rem == 0
    for side in (forward, reverse):
        for choices in side.values():
            assert len(choices) <= 2 and len({j for j, _ in choices}) == 1
    assert sum(map(len, forward.values())) == 477
    assert mass == 361383945728 and F(mass, 2**40) * F(31, 32) == ETA
    for p in profiles:
        if sum(SIZE[x] for x in p) > M_DIM - 1:
            continue
        nxt = {x: j for _, j, x in rises(p)}
        adj = {x: set() for x in nxt}
        for x, i in nxt.items():
            for y, j in nxt.items():
                if x != y:
                    join = x[:j] + (4 if i == j else y[j],) + x[j + 1:]
                    if (j, join) in forward.get(x, ()):
                        adj[x].add(y)
        for x in nxt:
            for y in adj[x]:
                if x in adj[y]:
                    assert nxt[x] == nxt[y]
                assert all(x not in adj[z] for z in adj[y])
    return mass


def check_pivot_code(parts=PARTS_189):
    assert len(parts) == 189
    max_len = max(len(p) for p in parts)
    assert max_len == 10
    subs = []
    for p in parts:
        arr = [0] * max_len
        for i, v in enumerate(p):
            arr[max_len - 1 - i] = v
        subs.append(frozenset(i + arr[i] for i in range(max_len)))
    assert len(set(subs)) == 189
    for s1, s2 in combinations(subs, 2):
        assert len(s1 ^ s2) >= 4
    area = sum(F(1, 1 << sum(p)) for p in parts)
    assert area == F(584645, 524288)
    uniform = prod(1 - F(1, 1 << i) for i in range(1, 41)) * (1 - F(1, 1 << 40))
    excl = F(2 * sum(comb(126, i) for i in range(max_len)), 1 << 126)
    B_val = uniform * area * (1 - excl)
    assert B_val > B_RAT
    return B_val


def third(a, b):
    res, p = 0, 1
    for _ in range(7):
        res += ((-a - b) % 3) * p
        a //= 3; b //= 3; p *= 3
    return res


def lines(pts):
    sp = sorted(pts); pset = set(sp)
    return [(x, y, z) for x, y in combinations(sp, 2) if y < (z := third(x, y)) and z in pset]


def split3(pts, zero, start):
    g = defaultdict(list)
    for t in lines(pts):
        ends = set(t) - zero
        assert len(ends) != 1
        for i, j in combinations(ends, 2):
            sgn = 1 if len(ends) == 3 else -1
            g[i].append((j, sgn)); g[j].append((i, sgn))
    lab = dict.fromkeys(zero, 0)
    for i in start + sorted(pts):
        if i in lab: continue
        lab[i] = 1; st = [i]
        while st:
            u = st.pop()
            for v, sgn in g[u]:
                if v in lab: assert lab[v] == lab[u] * sgn
                else: lab[v] = lab[u] * sgn; st.append(v)
    return [{x for x in pts if lab[x] == s} for s in (1, -1)]


def check_alphabets():
    T = set()
    for line in SEED_LU.splitlines():
        j, *ms = line.split()
        j = int(j)
        for i, h in enumerate(ms):
            v = int(h, 16)
            T.update(243 * j + 81 * i + k for k in range(81) if (v >> k) & 1)
    U = set(range(2187)) - {third(a, b) for a, b in combinations_with_replacement(T, 2)}
    E = {9, 18, 81, 162}
    C = {247, 494, 733, 973, 975, 980, 1222, 1466, 1706, 1946, 1948, 1950}
    M = T | E | C | {4, 972, 1952, 8, 976, 1944}
    assert (len(T), len(U), len(M)) == (160, 200, 182) and not (U & M)
    assert all(third(a, b) not in U for a, b in combinations_with_replacement(M, 2))
    du = Counter(v for t in lines(U) for v in t)
    u_zero = {x for x, v in du.items() if v == 10}
    u_p, u_n = split3(set(du), u_zero, [])
    assert (len(U - set(du)), len(u_p), len(u_n), len(u_zero)) == (64, 64, 64, 8)
    assert not (lines(u_zero) or lines(u_p) or lines(u_n))
    assert lines(C | E) == lines(C)
    phi = {x: ((x // 3) % 3 + (x // 729) % 3) % 3 for x in C}
    assert Counter(phi.values()) == {0: 4, 1: 4, 2: 4}
    assert all({phi[x] for x in t} == {0, 1, 2} for t in lines(C))
    m_p, m_n = split3(M, C | E, [4])
    for side, ctr, st in ((m_p, 1952, 972), (m_n, 976, 1944)):
        act = set(Counter(v for t in lines(side) for v in t))
        assert (len(side), len(act)) == (83, 59)
        for child in split3(act, {ctr}, [st]):
            dc = Counter(v for t in lines(child) for v in t)
            assert len(child) == 29 and Counter(dc.values()) == {11: 1, 1: 22}


def check_sync27():
    atoms = [a for grp in CLASSES for a in grp] + [SPECIAL]
    acls = {a: ci for ci, grp in enumerate(CLASSES) for a in grp}
    acls[SPECIAL] = 6
    for a in atoms:
        for b in atoms:
            for c in atoms:
                if ((((a ^ b) & c) | ((b ^ c) & a)) & 252) != 0:
                    continue
                for half in (0, 1):
                    if half == 0:
                        st = (a & 1) + (b & 1) + (c & 1)
                        en = (1 - ((a >> 1) & 1)) + (1 - ((b >> 1) & 1)) + (1 - ((c >> 1) & 1))
                    else:
                        st = ((a >> 1) & 1) + ((b >> 1) & 1) + ((c >> 1) & 1)
                        en = (1 - (a & 1)) + (1 - (b & 1)) + (1 - (c & 1))
                    if not (a == b == c):
                        assert st == 2 or en == 1
                    if st == en == 1:
                        assert SPECIAL not in (a, b, c)
                        ca, cb, cc = acls[a], acls[b], acls[c]
                        if half == 0:
                            assert S1_0[ca] + S1_0[cb] + S1_0[cc] <= 0
                            assert V1_0[ca] + V1_0[cb] + V1_0[cc] <= -1
                        else:
                            assert S1_1[ca] + S1_1[cb] + S1_1[cc] <= 0
                            assert V1_L[ca] + V1_L[cb] + V1_L[cc] <= 0
                    if st == en == 2:
                        assert SPECIAL not in (a, b, c)
                        ca, cb, cc = acls[a], acls[b], acls[c]
                        if half == 0:
                            assert S2_0[ca] + S2_0[cb] + S2_0[cc] <= 0
                            assert V2_0[ca] + V2_0[cb] + V2_0[cc] <= -1
                        else:
                            assert S2_1[ca] + S2_1[cb] + S2_1[cc] <= 0
                            assert V2_L[ca] + V2_L[cb] + V2_L[cc] <= 0


def exact_L27(Xi, Oi):
    ports0 = ((0, 0), (0, 0), (0, 1), (1, 0), (1, 1), (1, 1), (0, 1))
    ports1 = ((1, 1), (1, 1), (0, 1), (1, 0), (0, 0), (0, 0), (0, 1))
    cls_h = (0, 1, 0, 1, 0, 1, 1)
    cw = (
        (Oi**5, Oi**5, Oi**4, 0),
        (10 * Xi**3 * Oi**2, 5 * Xi**3 * Oi**2, 4 * Xi**3 * Oi, 6 * Xi**2 * Oi**2),
        (5 * Xi**3 * Oi**2, 5 * Xi**3 * Oi**2, 2 * Xi**3 * Oi, 3 * Xi**2 * Oi**2),
        (10 * Xi**2 * Oi**3, 5 * Xi**2 * Oi**3, 6 * Xi**2 * Oi**2, 4 * Xi * Oi**3),
        (5 * Xi**2 * Oi**3, 5 * Xi**2 * Oi**3, 3 * Xi**2 * Oi**2, 2 * Xi * Oi**3),
        (10 * Xi**4 * Oi, 5 * Xi**4 * Oi, 2 * Xi**4, 8 * Xi**3 * Oi),
        (2 * Xi**5, Xi**5, 0, 2 * Xi**4),
    )
    def mmul(A, B):
        return (A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3], A[2]*B[0]+A[3]*B[2], A[2]*B[1]+A[3]*B[3])
    def madd(A, B): return (A[0]+B[0], A[1]+B[1], A[2]+B[2], A[3]+B[3])
    def mpow(A, e):
        r = (1, 0, 0, 1); cur = A
        while e:
            if e & 1: r = mmul(r, cur)
            e >>= 1
            if e: cur = mmul(cur, cur)
        return r
    def pmul(p1, p2):
        out = {}
        for k1, m1 in p1.items():
            for k2, m2 in p2.items():
                k = k1 + k2; pr = mmul(m1, m2)
                out[k] = madd(out[k], pr) if k in out else pr
        return out
    def ppow(p, e):
        r = {0: (1, 0, 0, 1)}; cur = p
        while e:
            if e & 1: r = pmul(r, cur)
            e >>= 1
            if e: cur = pmul(cur, cur)
        return r
    def step_m(half, clist, kind):
        ports = ports0 if half == 0 else ports1
        m = [0, 0, 0, 0]
        for c in clist: u, v = ports[c]; m[2*u + v] += cw[c][kind]
        return tuple(m)
    mid_all = mmul(mpow(step_m(0, range(7), 0), 12), mpow(step_m(1, range(7), 0), 13))
    K_tot = [[0, 0], [0, 0]]
    for a in (0, 1):
        M0 = step_m(0, [c for c in range(7) if cls_h[c] == a], 1)
        for d in (0, 1):
            ML = step_m(1, range(7), 2 if d == 0 else 3)
            P = mmul(mmul(M0, mid_all), ML)
            K_tot[a][d] = P[0] + P[3]
    def bad_exact(s0, s1, v0, vL):
        p0b, p1b = {}, {}
        for c in range(6):
            u, v = ports0[c]; m = [0,0,0,0]; m[2*u+v] = cw[c][0]
            p0b[s0[c]] = madd(p0b[s0[c]], tuple(m)) if s0[c] in p0b else tuple(m)
            u, v = ports1[c]; m = [0,0,0,0]; m[2*u+v] = cw[c][0]
            p1b[s1[c]] = madd(p1b[s1[c]], tuple(m)) if s1[c] in p1b else tuple(m)
        mid = pmul(ppow(p0b, 12), ppow(p1b, 13))
        bad = [[0, 0], [0, 0]]
        for a in (0, 1):
            p0 = {}
            for c in range(6):
                if cls_h[c] != a: continue
                u, v = ports0[c]; m = [0,0,0,0]; m[2*u+v] = cw[c][1]
                p0[v0[c]] = madd(p0[v0[c]], tuple(m)) if v0[c] in p0 else tuple(m)
            left = pmul(p0, mid)
            for d in (0, 1):
                pL = {}
                for c in range(6):
                    u, v = ports1[c]; m = [0,0,0,0]; m[2*u+v] = cw[c][2 if d == 0 else 3]
                    pL[vL[c]] = madd(pL[vL[c]], tuple(m)) if vL[c] in pL else tuple(m)
                tot = 0
                for k1, m1 in left.items():
                    for k2, m2 in pL.items():
                        if k1 + k2 < 0:
                            P = mmul(m1, m2); tot += P[0] + P[3]
                bad[a][d] = tot
        return bad
    b1 = bad_exact(S1_0, S1_1, V1_0, V1_L)
    b2 = bad_exact(S2_0, S2_1, V2_0, V2_L)
    return [[K_tot[a][d] - b1[a][d] - b2[a][d] for d in (0, 1)] for a in (0, 1)]


def rate_test(z, x, b, c, R):
    a = z * ETA * b * x / 3
    w = z * c * B_RAT / (3 * b * x)
    q_up = F(int((R**b / a) * 10**24) + 1, 10**24)
    return q_up**(c * c - 1) < a * w**c


def check_bootstrap():
    prev_t = F(2)
    for idx, (z, s, v, p, q, Xi, Oi, t, J) in enumerate(ROUNDS):
        assert z == prev_t
        D = 12 + 44 * s
        N = 48 + 2 * D * v
        assert rate_test(z, F(1, 22), 249, 127, s)
        assert rate_test(z, F(1) / D, 635, 127, v)
        assert rate_test(z, (4 + 4 * z) / N, 141, 127, p)
        assert rate_test(z, F(1, 16), 181, 127, q)
        assert F(Xi, 10**8) < N * p and F(Oi, 10**8) < 64 + 128 * q
        Lmat = exact_L27(Xi, Oi)
        den = (10**(8 * 134)) * (t.numerator ** 964)
        num = (10**12) * (t.denominator ** 964)
        for i in (0, 1):
            for j in (0, 1):
                assert J[i][j] > 0 and J[i][j] * den <= Lmat[i][j] * num
        S12 = 10**12 + 1
        assert J[0][0] < S12 and J[1][1] < S12
        assert (S12 - J[0][0]) * (S12 - J[1][1]) <= J[0][1] * J[1][0]
        print(f"  round {idx}: z={float(z):.10f} -> target {float(t):.10f} PASS")
        prev_t = t
    return prev_t


def check_negative_controls():
    # Tamper 1: corrupt one mask in MASKS_625 -> must fail!
    bad_masks = list(MASKS_625)
    bad_masks[0] ^= 1
    try:
        check_flag_table(tuple(bad_masks))
        raise RuntimeError("Tamper 1 should have failed!")
    except AssertionError:
        pass
    # Tamper 2: inject a distance-2 collision into PARTS_189 -> must fail!
    bad_parts = list(PARTS_189)
    bad_parts[-1] = (1,)
    try:
        check_pivot_code(tuple(bad_parts))
        raise RuntimeError("Tamper 2 should have failed!")
    except AssertionError:
        pass
    print("  negative tamper controls (2/2): PASS")



def check_round_sources(tex, lean):
    """Match Table 2 and all three Perron matrices to both exact data sets."""
    import re

    def require(condition, where):
        if not condition:
            raise ValueError(f"bootstrap source mismatch: {where}")

    def one(pattern, text, where):
        values = re.findall(pattern, text, re.S)
        require(len(values) == 1, where)
        return values[0]

    # The table contains three full rate rows, then three threshold rows.
    table = one(r"Rd & \$z\$ (.*?)\\label\{tab:rounds\}", tex, "Table 2")
    rows = re.findall(r"(?m)^(\d+) & (.*?)\\\\[ \t]*$", table)
    require([i for i, _ in rows] == ["0", "1", "2"] * 2, "row indices")
    require(len(ROUNDS) == 3, "Python round count")
    for i, (z, s, v, p, q, xi, oi, t, matrix) in enumerate(ROUNDS):
        def cells(row):
            return [F(x) for x in re.findall(r"\$(?:\\mathbf\{)?([0-9.]+)\}?\$", row)]

        require(cells(rows[i][1]) == [z, s, v, p, q], f"TeX rates {i}")
        require(cells(rows[3+i][1]) == [F(xi, 10**8), F(oi, 10**8), t],
                f"TeX weights {i}")
        data = one(rf"def round{i} : RoundCert := \{{(.*?)\}}", lean, f"Lean round {i}")
        for key, value in zip("zsvpqt", [z, s, v, p, q, t], strict=True):
            n, d = one(rf"\b{key} := \((\d+), (\d+)\)", data, f"Lean {i} {key}")
            require(F(int(n), int(d)) == value, f"Lean {i} {key}")
        for key, value in [("Xi", xi), ("Oi", oi)]:
            require(int(one(rf"\b{key} := (\d+)", data, key)) == value, f"Lean {i} {key}")
        entries = [x for row in matrix for x in row]
        lean_j = one(r"J := ⟨([^⟩]+)⟩", data, f"Lean matrix {i}")
        tex_j = one(rf"J_{i} = \\begin\{{pmatrix\}}(.*?)\\end\{{pmatrix\}}", tex,
                    f"TeX matrix {i}")
        require([int(x) for x in lean_j.split(",")] == entries, f"Lean matrix {i}")
        require([int(x) for x in tex_j.replace(r"\\", "&").split("&")] == entries,
                f"TeX matrix {i}")


def check_published_parameters():
    from pathlib import Path
    root = Path(__file__).resolve().parent
    tex = (root / "paper.tex").read_text(encoding="utf-8")
    lean = (root / "BootstrapRecord.lean").read_text(encoding="utf-8")
    check_round_sources(tex, lean)
    # Historically printed X_2, then a one-unit change to a Lean numerator.
    controls = [(tex.replace("161.66482786", "161.66858735"), lean),
                (tex, lean.replace("5019981255377", "5019981255378"))]
    for mutated in controls:
        try:
            check_round_sources(*mutated)
        except ValueError:
            continue
        raise RuntimeError("round-source negative control was accepted")
    print("Table 2 and J_0 through J_2 match Lean and Python. Two mutations rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires enabled assertions. Remove -O or -OO.")
    check_published_parameters()
    mass = check_flag_table()
    print(f"[1/5] FlagTable2222 (m=4, 625 profiles, 477 edges, mass={mass}, eta={float(ETA):.12f}): PASS")
    B_val = check_pivot_code()
    print(f"[2/5] PivotCodeS20 (189 codewords, max_len=10, B_exact={float(B_val):.12f} > {float(B_RAT):.9f}): PASS")
    check_alphabets()
    print("[3/5] Alphabets7D (|U|=200, |M|=182, (-M-M) cap U = empty, nested 3-colorings): PASS")
    check_sync27()
    print("[4/5] Sync27 (all 27^3 triples, both halves, asymmetric (13,14) L=27 dim=964): PASS")
    final_t = check_bootstrap()
    print(f"[5/5] BootstrapRecord (3 rounds from z=2 -> target {final_t} = {float(final_t):.10f}): PASS")
    check_negative_controls()
    print("Finite checks passed. The cap-set transfer remains conditional.")
