"""Enumerate multiplicity partitions and certified bounds in units of pi.

Run from the article directory with Python 3.10 or later.
Only the subset-sum test and rational bound comparisons are computed here.
The optimality theorems are in ACMGI.Criterion and ACMGI.TwoOrigins.
"""
import argparse
import csv
from fractions import Fraction
from typing import Iterator
import sys

Pattern = tuple[int, ...]


def partitions(n: int, maximum: int) -> Iterator[Pattern]:
    """Descending parts give one representative of each unlabelled type."""
    if n == 0:
        yield ()
        return
    for part in range(min(n, maximum), 0, -1):
        for tail in partitions(n - part, part):
            yield (part,) + tail


def best_split(parts: Pattern) -> Pattern:
    """Recover a subset with the largest sum at most half the total."""
    target = sum(parts) // 2
    witness: dict[int, Pattern] = {0: ()}
    for part in parts:
        # Snapshot before adding this occurrence so it can be used only once.
        for total, group in list(witness.items()):
            if total + part <= target:
                witness.setdefault(total + part, group + (part,))
    return witness[max(witness)]


def interval(parts: Pattern) -> tuple[Fraction, str, Fraction, str]:
    """Return lower endpoint, relation to alpha/pi, upper endpoint and basis."""
    n = sum(parts)
    floor = Fraction(1, 2 * n)
    if len(parts) == 1:
        return floor, "=", floor, "fan"
    if len(parts) == 2:
        value = min(Fraction(1, 2 * parts[0]), Fraction(1, 4 * parts[1]))
        return value, "=", value, "5.5"
    if parts == (1, 1, 1):
        return Fraction(1, 4), "=", Fraction(1, 4), "5.9"
    k = sum(best_split(parts))
    if 2 * k == n:
        return floor, "=", floor, "5.8 (unattained)"
    # Reserve a smallest block at the opposite vertex. Its lamps can
    # all point towards the fan apex, including when its size exceeds one.
    bounds = [(Fraction(1, 4 * k), "split"),
              (Fraction(1, 2 * (n - parts[-1])), "shield")]
    upper, basis = min(bounds)
    assert floor < upper
    return floor, "<", upper, "5.8 + " + basis


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=10)
    args = parser.parse_args()
    if args.through < 1:
        parser.error("--through must be positive")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["n", "partition", "best subset", "K", "lower/pi",
                  "lower vs alpha", "upper/pi", "basis"])
    for n in range(1, args.through + 1):
        for parts in partitions(n, n):
            sub = best_split(parts)
            out.writerow([n, "+".join(map(str, parts)), "+".join(map(str, sub)),
                          sum(sub), *interval(parts)])


if __name__ == "__main__":
    main()
