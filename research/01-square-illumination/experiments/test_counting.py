"""Reproduce and independently check the finite counting example of ACMGI-001.

A row is a possible origin. Each column is a beam direction. Its bit mask
lists the targets it hits. Repeat columns when multiple directions induce
the same incidences. This checks the counting layer, not CAD sampling.
"""
from itertools import permutations, product
from collections import Counter
from math import factorial, prod
import unittest

Rows = tuple[tuple[int, ...], ...]
Pattern = tuple[int, ...]


def count(rows: Rows, parts: Pattern, targets: int) -> int:
    """Count labelled covers via inclusion-exclusion over missed targets."""
    return sum(
        (-1) ** subset.bit_count()
        * prod(sum((mask & subset) == 0 for mask in row) ** m
               for row, m in zip(chosen, parts))
        for chosen in permutations(rows, len(parts))
        for subset in range(1 << targets)
    )


def coefficients(rows: Rows, n: int, targets: int) -> dict[Pattern, int]:
    """Return weight-n coefficients of the unlabelled incidence polynomial.

    A descending tuple of parts encodes the monomial with those subscripts.
    One factor per origin enforces distinctness without enumerating injections.
    """
    result = {}
    for subset in range(1 << targets):
        terms = {(): 1}
        for row in rows:
            choices = sum((mask & subset) == 0 for mask in row)
            updated = dict(terms)
            for parts, value in terms.items():
                for h in range(1, n - sum(parts) + 1):
                    monomial = tuple(sorted(parts + (h,), reverse=True))
                    updated[monomial] = updated.get(monomial, 0) + value * choices**h
            terms = updated
        for parts, value in terms.items():
            if sum(parts) == n:
                result[parts] = result.get(parts, 0) + (-1) ** subset.bit_count() * value
    return result


def direct(rows: Rows, parts: Pattern, targets: int) -> int:
    """Brute force using bitwise union, without inclusion-exclusion."""
    total = 0
    for chosen in permutations(rows, len(parts)):
        choices = [row for row, m in zip(chosen, parts) for _ in range(m)]
        for assignment in product(*choices):
            union = 0
            for mask in assignment:
                union |= mask
            total += union == (1 << targets) - 1
    return total


class CountingTests(unittest.TestCase):
    def test_square_example(self):
        # Lower and upper open triangles. A lamp covering a triangle
        # also covers its boundary, including the full diagonal.
        rows = ((1, 2, 0), (0, 0, 2))
        for parts, expected in [((3, 1), 62), ((1, 3), 62), ((2, 2), 66)]:
            self.assertEqual(count(rows, parts, 2), expected)
            self.assertEqual(direct(rows, parts, 2), expected)

    def test_generating_polynomial(self):
        rows = ((1, 2, 0), (0, 0, 2))
        poly = coefficients(rows, 4, 2)
        self.assertEqual(poly[(3, 1)], 62)
        self.assertEqual(poly[(2, 2)], 33)

    def test_all_two_by_two_tables_with_two_targets(self):
        for a, b, c, d in product(range(4), repeat=4):
            rows = ((a, b), (c, d))
            for parts in ((1,), (2,), (1, 1), (2, 1), (3, 1), (2, 2), (1, 1, 1)):
                expected = direct(rows, parts, 2)
                self.assertEqual(count(rows, parts, 2), expected)
                poly = coefficients(rows, sum(parts), 2)
                labels = prod(factorial(m) for m in Counter(parts).values())
                self.assertEqual(poly.get(parts, 0) * labels, expected)


if __name__ == "__main__":
    unittest.main()
