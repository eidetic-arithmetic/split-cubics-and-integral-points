"""Independent finite checks of the arithmetic in the paper (standard library)."""

from fractions import Fraction
from itertools import product
from math import gcd


def check(statement, detail):
    if not statement:
        raise AssertionError(detail)


def split(d, x, y, z):
    h = 6*(d-1)
    X, Y = h*(2*x-1), h*(2*y-1)
    return (X*Y-1)*z == X+d*Y-(d+1)


def rational_points():
    for d in range(2, 102):
        h = 6*(d-1)
        x = Fraction(h+1, 2*h)
        z = Fraction(-(d+1), h-1)
        check(split(d, x, x, 0) and split(d, 0, 0, z), ("local", d))
        check(gcd(2*h, h-1) == 1, ("denominators", d))
        for X, Y, Z in ((2, 1, 1), (-2, -1, -2*d-3)):
            check(split(d, Fraction(X+h, 2*h), Fraction(Y+h, 2*h), Z), ("real", d))
            check(1-X*Y == -1 and X == 2*Y, ("signs", d))
        for x, y in product(range(-6, 7), repeat=2):
            X, Y = h*(2*x-1), h*(2*y-1)
            f, g = X*Y-1, X+d*Y-(d+1)
            check(0 < abs(g) < abs(f), ("growth", d, x, y))


def finite_fields():
    """Count all solutions and check each point over the first eight prime fields."""
    tested = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        for d in range(p):
            h = 6*(d-1) % p
            count = 0
            for x, y, z in product(range(p), repeat=3):
                X, Y = h*(2*x-1) % p, h*(2*y-1) % p
                f = (X*Y-1) % p
                if (f*z-X-d*Y+d+1) % p == 0:
                    count += 1
                    check(f or 2*h*(Y*z-1) % p or 2*h*(X*z-d) % p,
                          ("split singularity", p, d, x, y, z))
            # For h nonzero, the missing hyperbola has p-1 points,
            # of which two (one when d = 0) lift to an entire line.
            expected = p*p if h == 0 else p*p-(p-1)+p*(1 if d == 0 else 2)
            check(count == expected, ("split count", p, d, count, expected))
            tested += count
        count = 0
        for x, y, z in product(range(p), repeat=3):
            X, Y = (4*x-2) % p, (4*y-2) % p
            f = (X*X+Y*Y-1) % p
            if (f*z-X-Y+1) % p == 0:
                count += 1
                check(f or 4*(2*X*z-1) % p or 4*(2*Y*z-1) % p,
                      ("circle singularity", p, x, y, z))
        expected = p*p if p == 2 else p*p+p+(1 if p % 4 == 1 else -1)
        check(count == expected, ("circle count", p, count, expected))
        tested += count
    return tested


def exceptions():
    points = set()
    for X, Y in product(range(-2, 3), repeat=2):
        f, g = X*X+Y*Y-1, X+Y-1
        if f and g and g % f == 0:
            points.add((X, Y, g//f))
    check(points == {(-2,-1,-1), (-2,0,-1), (-1,-2,-1), (-1,-1,-3),
                     (-1,1,-1), (0,-2,-1), (0,0,1), (1,-1,-1), (1,1,1)}, "nine points")
    return sorted(points)


if __name__ == "__main__":
    rational_points()
    print("Local and real witnesses checked for 2 <= d <= 101.")
    print("Points checked over eight prime fields:", finite_fields())
    print("Exceptional triples off the three lines:", exceptions())
