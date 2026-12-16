"""Small fields for the binary seed statement. Uses only integer arithmetic.

The parameter theorem uses much larger fields. These cases test the field
construction, output bit convention and bias calculation independently.
Run with bash checked.sh python dnf/seed_check.py from graded-transfer.
"""
from functools import lru_cache
from itertools import product


def half_seed(n, s):
    """Integer formula for SmallBias.halfSeed for positive n, s."""
    assert n > 0 and s > 0
    w = s.bit_length() + 5
    length = (2 * w).bit_length()
    degree = 2 * (400 * w * (1 + length)**2 + 65536 * w) + 2 * w
    cost = w + length + 3 * degree + 1 + (7 + length) * degree
    return n.bit_length() + 2 * (11 + cost)


def outside_image(width, mul):
    """Find a unit vector outside the image of t -> t^2 + t by elimination."""
    pivots = {}
    for i in range(width):
        x = 1 << i
        y = mul(x, x) ^ x
        while y:
            j = y.bit_length() - 1
            if j not in pivots:
                pivots[j] = y
                break
            y ^= pivots[j]
    assert len(pivots) == width - 1
    return next(1 << i for i in range(width) if i not in pivots)


def binary_field(width):
    """Return multiplication on packed coordinates, with XOR as addition."""
    if width == 1:
        return lambda x, y: x & y
    assert width > 1 and width % 2 == 0
    half = width // 2
    sub = binary_field(half)
    c = outside_image(half, sub)
    mask = (1 << half) - 1

    @lru_cache(maxsize=65536)
    def mul(x, y):
        # (a + bZ)(u + vZ) in the basis 1, Z with Z^2 = Z + c.
        a, b = x & mask, x >> half
        u, v = y & mask, y >> half
        bv = sub(b, v)
        return (sub(a, u) ^ sub(bv, c)) | ((sub(a, v) ^ sub(b, u) ^ bv) << half)

    return mul


def sample(n, u, v, j, mul):
    word = 0
    z = v
    for i in range(n):
        word |= (1 ^ ((z >> j) & 1)) << i
        z = mul(z, u)
    return word


def parity_sums(count):
    table = count.copy()
    step = 1
    while step < len(table):
        for i in range(len(table)):
            if not (i & step):
                a, b = table[i], table[i + step]
                table[i], table[i + step] = a + b, a - b
        step *= 2
    return table


def check(width, n):
    mul = binary_field(width)
    size = 1 << width
    field = range(size)
    for x in field:
        assert mul(1, x) == x
        if x:
            assert len({mul(x, y) for y in field}) == size
    roots = [0] * (1 << n)
    for u in field:
        values = [0]
        power = 1
        for _ in range(n):
            values += [v ^ power for v in values]
            power = mul(power, u)
        for s, value in enumerate(values):
            roots[s] += int(value == 0)
    for j in (0, width - 1):
        count = [0] * (1 << n)
        for u, v in product(field, repeat=2):
            count[sample(n, u, v, j, mul)] += 1
        spectrum = parity_sums(count)
        assert spectrum[0] == size**2
        for s in range(1, 1 << n):
            # ExpectedSeed outputs true at coordinate zero, hence the sign.
            assert spectrum[s] == (-1)**s.bit_count() * size * roots[s]
            assert roots[s] <= s.bit_length() - 1
        # Agreement of the full signed DNF truth table with seed enumeration.
        # These signed tests include overlapping rules.
        masks = [(0b101, 0b001), (0b110, 0b100), (0b111, 0b010)]
        accept = lambda x: any((x & m) == a for m, a in masks)
        direct = sum(count[x] for x in range(1 << n) if accept(x))
        transformed = parity_sums([int(accept(x)) for x in range(1 << n)])
        assert (direct << n) == sum(a*b for a, b in zip(spectrum, transformed))
    print(f"b={width}, n={n}: both output coordinates checked on {size**2} seed pairs, "
          f"{(1 << n)-1} nonempty parity tests, max absolute bias {max(roots[1:])}/{size}")


if __name__ == "__main__":
    assert half_seed(4, 4) == 38369813
    for width, n in [(2, 3), (4, 5), (8, 7)]:
        check(width, n)
