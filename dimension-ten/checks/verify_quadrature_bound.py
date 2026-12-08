"""Exact check of the quadrature bound of claim25 (`quadratureErrorBound n < 31 / 10^25`).

Everything is done in exact rational arithmetic: `B = 1 / (97 * C(96,48)^2)` exactly, `pi` replaced by
its upper bracket 3141593/10^6 (`Real.pi_lt_d6` in the Lean development; 3141592/10^6 is the matching
lower bracket), `exp 2` by 738906/10^5 (from `Real.exp_one_lt_d9`), `1 - 2^(n-5) >= 1/2` and
`2^(100(n-5)) <= 2^-100` for `1 <= n <= 4`. The resulting upper bounds must be below 31/10^25.

The `n = 4` margin is about one percent, which is why the two-digit `pi` bracket 3.15 is not enough.
"""

from fractions import Fraction
import math
import sys

C = math.comb(96, 48)
B = Fraction(1, 97 * C * C)
PI_HI = Fraction(3141593, 10 ** 6)
E2_HI = Fraction(738906, 10 ** 5)
TARGET = Fraction(31, 10 ** 25)

assert str(C) == "6435067013866298908421603100", C


def upper(n):
    """Upper bound for quadratureErrorBound n, using only the brackets above."""
    f = math.factorial(n - 1)
    oneMinus = 1 - Fraction(1, 2 ** (5 - n))
    t1 = B * 2 ** 96 * Fraction(5, 2) ** (n - 1) * (PI_HI * 10 / 4) ** 5 / (f * oneMinus)
    t2 = B * 2 ** (n - 1) * E2_HI / f
    t3 = (PI_HI * 10 / 8) ** 5 * Fraction(1, 2 ** (100 * (5 - n))) / (f * (5 - n))
    return t1 + t2 + t3


def main():
    ok = True
    for n in (1, 2, 3, 4):
        ub = upper(n)
        below = ub < TARGET
        ok = ok and below
        print("n=%d  upper %.9e  below the target: %s  ratio %.6f"
              % (n, float(ub), below, float(ub / TARGET)))
    print("upper bound n=4: %.6e" % float(upper(4)))
    if not ok:
        print("FAIL")
        return 1
    print("all four cases below 31/10^25")
    return 0


if __name__ == "__main__":
    sys.exit(main())
