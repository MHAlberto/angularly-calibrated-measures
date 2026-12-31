"""Cross-check the published partition table by exhaustive enumeration."""

import csv
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import unittest

from partitions import best_split, interval, partitions

TABLE = Path(__file__).resolve().parents[1] / "notes" / "partitions.csv"


class PartitionTests(unittest.TestCase):
    def test_catalogue(self) -> None:
        with TABLE.open(encoding="ascii", newline="") as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual(len(rows), 138)
        self.assertEqual(Counter(r["lower vs alpha"] for r in rows), {"=": 80, "<": 58})
        for n in range(1, 11):
            # Generate nondecreasing tuples independently of the recursive generator.
            expected = {
                seq[::-1]
                for size in range(1, n + 1)
                for seq in combinations_with_replacement(range(1, n + 1), size)
                if sum(seq) == n
            }
            self.assertCountEqual(partitions(n, n), expected)
            for row in (r for r in rows if int(r["n"]) == n):
                parts = tuple(map(int, row["partition"].split("+")))
                expected.remove(parts)
                k = max(sum(s) for size in range(len(parts) + 1)
                        for s in combinations(parts, size) if 2 * sum(s) <= n)
                witness = best_split(parts)
                self.assertEqual(sum(witness), k)
                self.assertEqual(row["best subset"], "+".join(map(str, witness)))
                self.assertEqual(int(row["K"]), k)
                lo, relation, hi, basis = interval(parts)
                self.assertEqual((lo, relation, hi, basis),
                                 (Fraction(row["lower/pi"]), row["lower vs alpha"],
                                  Fraction(row["upper/pi"]), row["basis"]))
                self.assertEqual(relation == "=", lo == hi)
                self.assertTrue(Fraction(1, 2 * n) <= lo <= hi)
                self.assertEqual(hi == Fraction(1, 2 * n), len(parts) == 1 or 2 * k == n)
            self.assertFalse(expected)

    def test_examples(self) -> None:
        self.assertEqual(interval((3, 2, 1))[:3], (Fraction(1, 12), "=", Fraction(1, 12)))
        self.assertEqual(interval((4, 1, 1))[:3], (Fraction(1, 12), "<", Fraction(1, 10)))
        self.assertEqual(interval((5, 2, 2))[:3], (Fraction(1, 18), "<", Fraction(1, 16)))
        self.assertEqual(interval((1, 1, 1))[:3], (Fraction(1, 4), "=", Fraction(1, 4)))


if __name__ == "__main__":
    unittest.main()
