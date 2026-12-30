"""Exact chord-moment test for Theorem 6.4. Python standard library only."""
from fractions import Fraction as F
from math import gcd, lcm


def mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def power(a, k):
    p = [F(1)]
    for _ in range(k):
        p = mul(p, a)
    return p


# Basis U^i V^j, U=x^2+y^2 and V=x^2 y^2.
basis = [(k-2*j, j) for k in range(5) for j in range(k//2 + 1)]


def row(t):
    a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    s = a+b
    B = F(1, 4)-2+s*s
    assert B > 0 and a*a+b*b == 1
    U = [2-s*s, F(0), F(1)]
    V = power(mul([s*a-1, a], [s*b-1, b]), 2)
    out = []
    for i, j in basis:
        p = mul([s, F(1)], mul(power(U, i), power(V, j)))
        # Integrate after dividing by B^(5/2), with B the squared half-chord.
        out.append(sum(v*B**k*F(16, (2*k+1)*(2*k+3)*(2*k+5))
                       for k, v in enumerate(p[::2])))
    return out


def kernel(matrix):
    a = [r[:] for r in matrix]
    pivots = []
    for j in range(len(basis)):
        i = len(pivots)
        h = next((h for h in range(i, len(a)) if a[h][j]), None)
        if h is None:
            continue
        a[i], a[h] = a[h], a[i]
        a[i] = [v/a[i][j] for v in a[i]]
        for h in range(len(a)):
            if h != i:
                a[h] = [x-a[h][j]*y for x, y in zip(a[h], a[i])]
        pivots.append(j)
    for j in range(len(basis)):
        if j in pivots:
            continue
        w = [F(0)]*len(basis)
        w[j] = F(1)
        for i, col in enumerate(pivots):
            w[col] = -a[i][j]
        m = lcm(*(x.denominator for x in w))
        v = [int(m*x) for x in w]
        assert gcd(*v) == 1
        assert all(sum(x*y for x, y in zip(r, v)) == 0 for r in matrix)
        yield v


if __name__ == "__main__":
    # Degree <= 17 on the circle gives degree <= 34 after clearing denominators.
    matrix = [row(F(k, 200)) for k in range(65, 100)]
    vectors = list(kernel(matrix))
    print("Basis", basis)
    print("Rank", len(basis)-len(vectors), "nullity", len(vectors))
    for v in vectors:
        print(v)
