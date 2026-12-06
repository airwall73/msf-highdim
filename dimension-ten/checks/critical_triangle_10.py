"""Check the two triangle smallness inequalities using outward SRW bounds."""

import json
from fractions import Fraction
from pathlib import Path


def check(data_path):
    data = json.loads(Path(data_path).read_text())
    denominator = int(data["denominator"])
    interval = {
        (n, tuple(x)): (Fraction(int(lo), denominator), Fraction(int(hi), denominator))
        for n, x, lo, hi in data["rows"]
    }
    p2 = Fraction(16972096665, 321732209477)
    alpha = Fraction(18, 19)
    delta = Fraction(787, 100000)
    prefactor = 3 * delta * (Fraction(5, 4) * alpha) ** 4
    bare_at_zero = alpha**3 * interval[3, ()][1]
    bare_off_zero = alpha**3 * interval[3, (1,)][1]
    square_at_zero = interval[4, ()][1]
    square_two_steps = square_at_zero - 2 * interval[3, ()][0] + interval[2, ()][1]
    triangle_bar = max(bare_at_zero - 1, bare_off_zero) + prefactor * square_at_zero
    triangle_open = (20 * p2 + delta) * (bare_off_zero + prefactor * square_two_steps)
    hara = 2 * triangle_open * (1 + triangle_bar)
    fitzner = triangle_open * (1 + 2 * triangle_bar)
    assert triangle_bar < Fraction("0.38464")
    assert triangle_open < Fraction("0.29280")
    assert hara < Fraction("0.811") and fitzner < Fraction("0.519")
    for name, value in (("triangle_bar", triangle_bar), ("triangle_open", triangle_open),
                        ("hara", hara), ("fitzner", fitzner)):
        print(f"{name} upper bound {float(value):.9f}")


if __name__ == "__main__":
    import sys

    check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("srw10_cert.json"))
