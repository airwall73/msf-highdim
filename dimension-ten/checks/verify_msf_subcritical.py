"""Exact arithmetic for the subcritical estimates on Z^9 and Z^10.

Run with Python 3. Only the optional reporting of rounded values uses floats.
The short polygon counts are generated from scratch.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, isqrt
import sys


def polygon_shapes(length):
    """Oriented rooted simple cycles, modulo signed coordinate permutations."""
    axes = length // 2
    counts = [0] * (axes + 1)
    origin = (0,) * axes
    path = {origin}

    def extend(point, steps_left, used_axes):
        if steps_left == 1:
            if sum(map(abs, point)) == 1:
                counts[used_axes] += 1
            return
        for axis in range(min(axes, used_axes + 1)):
            directions = (1,) if axis == used_axes else (-1, 1)
            for direction in directions:
                neighbor = list(point)
                neighbor[axis] += direction
                neighbor = tuple(neighbor)
                if neighbor in path or sum(map(abs, neighbor)) > steps_left - 1:
                    continue
                path.add(neighbor)
                extend(neighbor, steps_left - 1, max(used_axes, axis + 1))
                path.remove(neighbor)

    extend(origin, length, 0)
    return counts


def return_counts(dimension, max_half_length):
    """The n-th entry counts all rooted closed walks of length 2n."""
    multinomial_squares = [1] + [0] * max_half_length
    for _ in range(dimension):
        multinomial_squares = [
            sum(comb(n, k) ** 2 * multinomial_squares[n-k] for k in range(n+1))
            for n in range(max_half_length + 1)
        ]
    return [comb(2*n, n) * value for n, value in enumerate(multinomial_squares)]


def cyclic_return_counts(returns, s, max_half_length):
    # Expand (1-z²)/(1+s z²) times sum_m returns[m] (z/(1+s z²))^(2m).
    coefficients = [
        sum(returns[j] * (-s)**(n-j) * comb(n+j, n-j) for j in range(n+1))
        for n in range(max_half_length + 1)
    ]
    nonbacktracking = [0] + [
        coefficients[n] - coefficients[n-1] for n in range(1, max_half_length+1)
    ]
    return [
        nonbacktracking[n] - (s-1) * sum(nonbacktracking[1:n])
        for n in range(max_half_length+1)
    ]


def interval_for_moments(d, returns):
    D, N = 2*d, len(returns)-1
    values = [F(count, D**(2*n)) for n, count in enumerate(returns)]
    U = sum(values)
    V = sum(2*n * value for n, value in enumerate(values))
    gaussian = 1
    while gaussian**2 < 4 * F(22*d, 7*16)**d:
        gaussian += 1
    scale = F(1, N**(d//2))
    if d % 2:
        scale /= isqrt(N)
    upper_U = U + 2*gaussian*scale*N/(d-2)
    upper_V = V + 4*gaussian*scale*N**2/(d-4)
    return U, upper_U, upper_V


def certify(d, shapes):
    D, s = 2*d, 2*d-1
    q = F(1, s)
    p = q * (1 + F((D-3)**2 + 1, s**4-s*(s-1)))
    # These are the numerators of (I-pM)^(-1) 1 in the order A,B,C.
    determinant = 1 - (s-1)*p - (s-1)*p**2 - p**3
    vector = [(1+p+p**2)/determinant, (1+p)/determinant, 1/determinant]
    rows = ((1, s-1, 0), (1, s-2, 1), (1, s-2, 0))
    for i, row in enumerate(rows):
        assert vector[i] > 0
        assert vector[i] - p*sum(a*b for a, b in zip(row, vector)) == 1
    returns = return_counts(d, 160)
    lower_U, upper_U, upper_V = interval_for_moments(d, returns)
    nb_mass = (1-q)*upper_U - 1
    nb_derivative = -F(2,D)*lower_U + F((s-1)**2, s*D)*upper_V
    log_derivative = -F(2,s-1) + F(2,s*s-1)
    # If the two arms differ by at least four steps, the reverse attempted
    # edge at the earlier site was necessarily tested and found closed.
    all_cyclic = F(s,2*D) * (
        (1+2*p+(1-p)*log_derivative)*nb_mass + (1-p)*nb_derivative
    )
    cyclic = cyclic_return_counts(returns, s, max(shapes)//2)
    polygon_bound = all_cyclic
    for length, counts in shapes.items():
        polygons = sum(
            count * 2**k * factorial(d)//factorial(d-k)
            for k, count in enumerate(counts)
        )
        weight = F(length+1, 2) - p*(length//2-1)
        polygon_bound += weight * (polygons*p**length - cyclic[length//2]*q**length)
    denominator = F(D-2,D)*polygon_bound - (s*p-1)
    assert denominator > 0 and D*p > polygon_bound
    lower_chi = 1 + (D*p-polygon_bound)/denominator
    upper_chi = 1 + D*p*vector[0]
    assert polygon_bound < {9: F(13515186, 10**9), 10: F(10087186, 10**9)}[d]
    print(f"d={d}, p={p}, B upper bound approx. {float(polygon_bound):.10f}, "
          f"susceptibility bounds approx. {float(lower_chi):.6f}, {float(upper_chi):.6f}")
    return lower_chi, upper_chi


def canonical_history(steps):
    # Axis names and signs are determined by their first appearance.
    labels = {}
    result = []
    for step in steps:
        axis = abs(step)
        if axis not in labels:
            labels[axis] = (len(labels)+1) * (1 if step > 0 else -1)
        result.append(labels[axis] if step > 0 else -labels[axis])
    return tuple(result)


def forced_chords(history, step):
    displacement = Counter()
    distance = 0
    chords = 0
    for move in (step,) + history[::-1]:
        axis = abs(move)
        old = displacement[axis]
        displacement[axis] += 1 if move > 0 else -1
        distance += abs(displacement[axis]) - abs(old)
        if distance == 0:
            return None  # A simple path cannot return to this earlier vertex.
        if distance == 1:
            chords += 1
    return chords - 1  # Exclude the path edge just traversed.


def certify_seven_step_history(d):
    p = {9: F(5926938, 10**8), 10: F(5294834, 10**8)}[d]
    states = [(1,)*7]
    identifiers = {states[0]: 0}
    rows = []
    for history in states:
        axes = max(map(abs, history))
        counts = Counter()
        for step in range(-axes, axes+2):
            if step == 0:
                continue
            multiplicity = 2*(d-axes) if step == axes+1 else 1
            chords = forced_chords(history, step)
            if chords is None or not multiplicity:
                continue
            target = canonical_history(history[1:] + (step,))
            if target not in identifiers:
                identifiers[target] = len(states)
                states.append(target)
            counts[identifiers[target], chords] += multiplicity
        rows.append(counts)
    assert len(rows) == 3715
    # Common denominator for p*(1-p)^j, where j <= 3.
    a, b = p.numerator, p.denominator
    denominator = b**4
    integer_rows = [
        [(target, count*a*(b-a)**chords*b**(3-chords))
         for (target, chords), count in row.items()] for row in rows
    ]
    def multiply(vector):
        return [sum(weight*vector[target] for target, weight in row)
                for row in integer_rows]
    # Any positive vector with Mt < t proves strict contraction. Construct
    # a candidate by power iteration and verify the inequality exactly.
    vector = [10**12] * len(rows)
    for _ in range(64):
        values = multiply(vector)
        scale = max(values)
        vector = [(value*10**12 + scale//2)//scale for value in values]
    assert min(vector) > 0
    assert all(value < denominator*v for value, v in zip(multiply(vector), vector))
    print(f"d={d}, proved p_c > {p} by the seven-step history estimate")


if __name__ == "__main__":
    shapes = {n: polygon_shapes(n) for n in (4, 6, 8, 10)}
    for dimension in (9, 10):
        lower, upper = certify(dimension, shapes)
        assert lower > {9: F(11372,100), 10: F(15359,100)}[dimension]
        assert upper < {9: F(282850,100), 10: F(388283,100)}[dimension]
        if "--geodesic" in sys.argv:
            certify_seven_step_history(dimension)
