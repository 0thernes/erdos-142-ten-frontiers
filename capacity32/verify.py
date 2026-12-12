"""Exact 32-step cap-set certificate. Python 3.10+, standard library only.

Run from this directory with python -B verify.py. The checker assumes Lu's
Lemma 5.1 (Table 2), seven-dimensional alphabets and filling argument.
The 27 masks and layout are due to Linge's G33 experiment on LaVerdi's family.
All walk weights are computed afresh. No code or result file from those
repositories is run. See paper.tex for the mathematical reduction.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path

ROWS = (18, 29, 39, 46, 57, 75, 78, 85, 99, 109, 116, 120, 135, 139,
        156, 170, 173, 177, 180, 198, 205, 209, 216, 226, 229, 233, 236)
TYPES = ((0, 0, 0, 0), (0, 0, 3, 1), (0, 1, 3, 0),
         (1, 0, 2, 1), (1, 1, 2, 0), (1, 1, 4, 1))
FIRST = (1, 3, 5, 0, 2, 0)
OTHER = (1, 2, 3, 0, 1, 0)
SCALE = 10**20
ETA = F(313436531305, 10**12)
B = {b: F(k, 10**12) for b, k in (
    (144, 328092514121), (182, 328035264355), (183, 328032524173),
    (252, 327984670844), (641, 327904358794))}
TILT = F(1000001, 1000000)


def require(ok, error):
    if not ok:
        raise ValueError(error)


def kind(r):
    return r & 1, 1 - (r >> 1 & 1), (r & 236).bit_count(), 1 - (r >> 4 & 1)


def audit(rows=ROWS, first=FIRST, other=OTHER, zeros=21, cutoff=33):
    require(len(rows) == 27 and len({r >> 2 for r in rows}) == 27 and
            all(type(r) is int and 0 <= r < 256 for r in rows), "invalid projection")
    live, counts = set(), [0, 0, 0]
    for a, b, c in combinations_with_replacement(rows, 3):
        if a == c:
            continue
        two = (a & b & ~c) | (a & c & ~b) | (b & c & ~a)
        require(two != 0, "missing eight-bit witness")
        if two >> 2:
            continue
        trip = tuple(map(kind, (a, b, c)))
        s = sum(x[0] for x in trip)
        t = sum(x[1] for x in trip)
        require(s == 2 or t == 1, "port propagation")
        if s == t:
            live.update((a, b, c))
            counts[s] += 1
            if s == 2:
                for w, limit in ((first, 5), (other, 3)):
                    require(sum(w[TYPES.index(x)] for x in trip) <= limit, "score violation")
    require(set(rows) - live == {236} and counts[1:] == [30, 30], "state census")
    require(set(map(kind, live)) == set(TYPES), "live types")
    require(3*zeros < 2*32 and 3*cutoff > 5+31*3, "separation")
    require(9 > 2**3 and 36*32 - 8 == 1144, "seed and dimensions")
    # Paraboloid (i,j,i^2+j^2). A sum of two squares vanishes mod 3 only at 0.
    cap = [(i, j, (i*i+j*j) % 3) for i in range(3) for j in range(3)]
    for a, b, c in combinations_with_replacement(cap, 3):
        require(a == c or any(sum(t) % 3 for t in zip(a, b, c)), "seed cap")


def prices(z, witness):
    """Proposition 5.2 with the printed lower endpoints, never rounded up."""
    s, v, p, q = (F(a, 10**14) for a in witness)
    require(min(s, v, p, q, z) > 0, "positive prices")
    beta = z/3

    def check(b, t, h):
        require(h*(h - beta*ETA*t) < beta**2*ETA*B[b], f"root test {b}")

    check(252, F(251, 22), s**251)
    d = 12 + 44*s
    check(641, 640/d, v**640)
    n = 48 + 2*d*v
    x, y = (4 + 4*z)/n, F(1, 16)
    check(144, 137*x + 6*y, p**137*q**6)
    u = beta*ETA*(3*x + 180*y)
    check(182, 3*beta*B[183]/u + 178*y, p**9*q**718/u**3)
    return n*p, 128*q


def matrix(x, y, target, upper):
    """Interval DP. Keys are initial port, current port, output, input, Z, H.
    A negative Z means a blocker was seen. Cap H at the acceptance threshold.
    Divide by the appropriate target power at each step, even for blockers.
    """
    def rnd(a, b):
        return (a+b-1)//b if upper else a//b

    def transitions(t):
        edges = [defaultdict(int), defaultdict(int)]
        dim = 36 - (t == 0) - 7*(t == 16)
        for r in ROWS:
            i, j, n, a = kind(r)
            b = (r >> 5 & 1) if t == 16 else 0
            marks = n-b
            ordinary = 5-(t == 16)-marks
            w = x**marks*(64+y)**ordinary*2**(a if t else 0)/target**dim
            h = -1 if r == 236 else (OTHER if t else FIRST)[TYPES.index(kind(r))]
            key = (j, a if t == 0 else 0, b, h)
            edges[i][key] += rnd(SCALE*w.numerator, w.denominator)
        return edges

    tables = {t: transitions(t) for t in (0, 1, 16)}
    states = {(i, i, 0, 0, 0, 0): SCALE for i in range(2)}
    for t in range(32):
        edges = tables.get(t, tables[1])
        nxt = defaultdict(int)
        for (start, i, a, b, z, h), w in states.items():
            for (j, out, child, score), v in edges[i].items():
                if z < 0 or score < 0:
                    zz, hh = -1, 0
                else:
                    zz, hh = min(22, z+1-i), min(33, h+score)
                nxt[start, j, a+out, b+child, zz, hh] += v*w
        states = {k: rnd(w, SCALE) for k, w in nxt.items()}
    m = [0]*4
    for (start, end, a, b, z, h), w in states.items():
        if start == end and (z < 0 or (z <= 21 and h == 33)):
            m[2*a+b] += w
    return tuple(m)


def perron(matrix4, upper):
    a, b, c, d = matrix4
    j = SCALE if upper else SCALE+1
    require(min(a, b, c, d) > 0 and max(a, d) < j, "matrix range")
    gap = (j-a)*(j-d)-b*c
    require(gap > 0 if upper else gap < 0, "spectral separation")
    return abs(gap)*10**18//SCALE**2

# Targets in increasing order, then s, v, p, q in units of 10^-14.
CHAIN = (
    ("2.229315", (100349905862158, 100136922663505, 100569128039270, 100481409256864)),
    ("2.22965637", (100393312456745, 100153855445246, 100697369698293, 100541204015176)),
    ("2.2296568634", (100393373699097, 100153879332550, 100697552143828, 100541288416084)),
    ("2.22965686416", (100393373787607, 100153879367073, 100697552407509, 100541288538064)),
    ("2.22965686417", (100393373787743, 100153879367126, 100697552407915, 100541288538252)),
)


def run():
    audit()
    z = F(2)
    data = []
    for name, w in CHAIN:
        target = F(name)
        require(target > z, "chain order")
        x, y = prices(z, w)
        bounds = []
        for i, (a, b) in enumerate(((0, 0), (-718, 9), (6, -137))):
            bounds.append(matrix(x*TILT**a, y*TILT**b, target, i != 0))
        margins = [perron(m, i != 0) for i, m in enumerate(bounds)]
        print(name, "determinant margins x 10^18 (floor)", *margins, flush=True)
        data.append((name, bounds))
        z = target
    require(z == F(222965686417, 10**11), "endpoint")
    return data


def lean_text(data):
    def mat(values):
        return "⟨" + ", ".join(map(str, values)) + "⟩"

    parts = []
    for name, bounds in data:
        parts.append("  -- Normalized by (" + name + ")^1144\n  (" +
                     ",\n   ".join(map(mat, bounds)) + ")")
    return ",\n".join(parts)


if __name__ == "__main__":
    cert = run()
    source = Path(__file__).with_name("Spectral.lean")
    text = source.read_text(encoding="utf8")
    table = text.split("def packets : List Packet := [\n", 1)[1].split("\n]", 1)[0]
    require(table == lean_text(cert), "Lean data differ")
    print("PASS: five triples of normalized matrix bounds agree with Spectral.lean")
