"""Negative controls and a brute-force three-step oracle for verify_walk.py."""
import unittest
from fractions import Fraction as F
from itertools import product

import verify_walk as w


class CheckWalk(unittest.TestCase):
    def test_directed_certificate(self):
        import verify as v
        self.assertEqual(set(v.ROWS), set(w.ROWS))
        self.assertEqual((v.FIRST, v.OTHER), (w.SPECIAL, w.ORDINARY))
        self.assertEqual([t for t, _ in v.CHAIN], [t for t, *_ in w.STEPS])
        with self.assertRaises(ValueError):
            v.audit(zeros=22)
        with self.assertRaises(ValueError):
            v.audit(cutoff=32)
        with self.assertRaises(ValueError):
            v.audit(other=(1, 2, 4, 0, 1, 0))
        with self.assertRaises(ValueError):
            v.perron((1, 2, 3, 4), False)
        with self.assertRaises(ValueError):
            v.perron((v.SCALE-1, 1, 1, v.SCALE-1), True)
        with self.assertRaises(ValueError):
            v.prices(F(2), (10**15,) * 4)

    def test_raw_rows(self):
        live, stats = w.structure()
        self.assertEqual(set(w.ROWS) - set(live), {236})
        self.assertEqual(stats[:2], (30, 30))
        self.assertEqual(stats[3:], (2, 3, 5))
        self.assertEqual(stats[2], [(0, 0, 0, 0), (0, 0, 3, 1), (0, 1, 3, 0),
                                   (1, 0, 2, 1), (1, 1, 2, 0), (1, 1, 4, 1)])

    def test_bad_rows(self):
        with self.assertRaisesRegex(ValueError, "bad rows"):
            w.structure(rows=w.ROWS[:-1] + (w.ROWS[0],))
        with self.assertRaisesRegex(ValueError, "no witness"):
            w.structure(rows=w.ROWS[:-1] + (0,))

    def test_bad_windows(self):
        for values, error in [({"upper": 22}, "state 1"),
                              ({"lower": 32}, "state 2"),
                              ({"special": (2, 4, 6, 1, 3, 1)}, "state 2"),
                              ({"te": 32}, "dimensions")]:
            with self.subTest(values=values), self.assertRaisesRegex(ValueError, error):
                w.structure(**values)

    def test_prices_and_tilts(self):
        target, *witnesses = w.STEPS[0]
        for i in range(4):
            values = witnesses[:]
            values[i] = "2"
            with self.subTest(i=i), self.assertRaisesRegex(ValueError, "price failure"):
                w.prices(2, *values)
        x, y = w.prices(2, *witnesses)
        with self.assertRaisesRegex(ValueError, "nonpositive or trivial"):
            w.spectral(x, y, target, t=1)
        with self.assertRaisesRegex(ValueError, "main spectral"):
            w.spectral(x, y, "2.23")
        with self.assertRaisesRegex(ValueError, "tail spectral"):
            w.spectral(x, y, "2.22")

    def test_three_steps(self):
        # Compare raw enumeration with the dynamic program. X=3 and Y=5 make
        # every product integral before dividing out the common grid.
        expected = [[0, 0], [0, 0]]
        ids, _ = w.structure()
        for path in product(w.ROWS, repeat=3):
            if any((path[i] & 1) == ((path[i-1] >> 1) & 1) for i in range(3)):
                continue
            if 236 not in path:
                a, b, c = map(ids.get, path)
                if sum(r % 2 == 0 for r in path) > 1:
                    continue
                if w.SPECIAL[a] + w.ORDINARY[b] + w.ORDINARY[c] < 4:
                    continue
            value = 1
            for pos, r in enumerate(path):
                for i in range(2, 8):
                    if (pos, i) in ((0, 4), (2, 5)):
                        continue
                    marked = (r >> i) & 1
                    value *= (2, 1)[marked] if i == 4 else (69, 3)[marked]
            expected[1-(path[0] >> 4 & 1)][path[2] >> 5 & 1] += value
        for up in (False, True):
            result = w.matrix(F(3), F(5), up, n=3, te=2, upper=1, lower=4)
            self.assertEqual([[F(x, w.GRID**14) for x in row] for row in result],
                             expected)


if __name__ == "__main__":
    unittest.main()
