from math import atan2, degrees


def dark(x, y):
    return 45 < degrees(atan2(y, x)) < 46


def misses(m):
    # Scale invariance lets us use integer coordinates.
    return [(i, j) for i in range(m + 1)
            for j in range(m + 1) if dark(i, j)]


if __name__ == "__main__":
    assert dark(0.9, 0.915)
    assert all(not misses(m) for m in range(1, 30))
    assert misses(30) == [(29, 30)]
    for m in (10, 20, 29, 30, 50, 100):
        print(m, (m + 1)**2, len(misses(m)))
