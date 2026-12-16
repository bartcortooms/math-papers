"""Random access to the matrix of SharpSpan.Joint.combined, with zero-based indices.

Use 'python3 encoder.py N COLUMN ROW' to read one bit, or '--check' for
examples. The greedy search caches small bitsets for speed. The paper
uses a streaming implementation for its asymptotic workspace bound.
"""
from functools import lru_cache


def width(n):
    return 1 << (n.bit_length() - 1).bit_length()


def mul(x, y, w):
    """Multiply in the tower of fields. The missing value is the top bit."""
    if x < 2:
        return x * y
    if y < 2:
        return y * x
    a = w // 2
    mask = (1 << a) - 1
    x0, x1 = x & mask, x >> a
    y0, y1 = y & mask, y >> a
    high = mul(x1, y1, a)
    lo = mul(x0, y0, a) ^ mul(1 << (a - 1), high, a)
    hi = mul(x0, y1, a) ^ mul(x1, y0, a) ^ high
    return lo | hi << a


def power(x, exponent, w):
    z = 1
    while exponent:
        if exponent & 1:
            z = mul(z, x, w)
        x = mul(x, x, w)
        exponent >>= 1
    return z


@lru_cache(maxsize=2)
def greedy(b):
    n = 1 << b
    # Bit y of masks[r] is the dot product of r and y.
    masks = [sum(((r & y).bit_count() & 1) << y for y in range(n)) for r in range(n)]
    alive = [0] + [(1 << n) - 2] * (n - 1)
    old = n * n  # Includes pairs containing zero in the first denominator.
    valid = (n - 1) ** 2
    rows = []
    for _ in range(8 * b):
        for r, mask in enumerate(masks):
            killed = sum((active & mask).bit_count() for x, active in enumerate(alive)
                         if mask >> x & 1)
            if 4 * (valid - killed) <= 3 * old:
                rows.append(r)
                old = valid = valid - killed
                alive = [active & ~mask if mask >> x & 1 else active
                         for x, active in enumerate(alive)]
                break
        else:
            raise ArithmeticError("No row satisfies the greedy inequality")
    if old:
        raise ArithmeticError("Some nonzero word pairs never met")
    return tuple(rows)


def code_entry(m, j, i):
    """Bit i of C times input basis vector j. The data length m is dyadic."""
    w = width(m)
    b = width(w)
    outer, tail = divmod(i, 16 * w)
    inner, row = divmod(tail, 8 * b)
    block, offset = divmod(j, w)
    symbol = mul(1 << offset, power(outer, block, w), w)
    value = 0
    for shift in range(w - b, -1, -b):
        value = mul(value, inner, b) ^ ((symbol >> shift) & ((1 << b) - 1))
    return (value & greedy(b)[row]).bit_count() & 1


def dimensions(n):
    """Data columns, code length, target dimension, used columns, total rows."""
    if n < 1:
        raise ValueError("Positive input length required")
    if n < 2**25:
        return n, 0, 0, n, 1
    m = 1 << (n.bit_length() - 10)
    h, d = 32 * m, m // 32
    return m, h, d, m + 2*h + 2*d, h + 2*d


def entry(n, column, row):
    m, h, d, used, rows = dimensions(n)
    if not (0 <= column < n and 0 <= row < rows):
        raise IndexError("Column or row outside the matrix")
    if n < 2**25:
        return 1
    if column >= used:
        return 0
    if column < m:
        return code_entry(m, column, row) if row < h else 0
    i, bit = divmod(column - m, 2)
    if i < h:
        if row < h:
            return int(row == i)
        return code_entry(m, row-h, i) if bit and row < h+d else 0
    k = i - h
    return int(row == h+d+k or (bit and row == h+k))


def target(n, row):
    _, h, d, _, rows = dimensions(n)
    if not 0 <= row < rows:
        raise IndexError("Row outside the target")
    return int(row >= h+d)


def check():
    for w in (2, 4, 8):
        for x in range(1, 1 << w):
            if power(x, (1 << w) - 1, w) != 1:
                raise ArithmeticError("Tower multiplication")
    for m in (4, 8):
        columns = [sum(code_entry(m,j,i) << i for i in range(32*m)) for j in range(m)]
        words = [0]
        for c in columns:
            words += [x ^ c for x in words]
        if not all(x & y for x in words[1:] for y in words[1:]):
            raise ArithmeticError("Intersection failure")
    print("Inner rows", greedy(4)[:12])
    print("Tower products", [mul(x, 3, 4) for x in range(16)])
    print("First bit of encoded word 11", sum(code_entry(4,j,0) for j in (0,1,3)) % 2)
    for k in (25, 59, 60, 61, 62):
        n = 2**k
        m, h, d, used, rows = dimensions(n)
        if entry(n, used-1, rows-1) != target(n, rows-1) or entry(n, used, 0):
            raise ArithmeticError("Selector or padding")
        if entry(n, used-2, h+d-1) or not entry(n, used-1, h+d-1):
            raise ArithmeticError("Target coefficients")
        print("Dimensions", n, m, d, h, used)
    n = 2**59
    m, h, d, used, rows = dimensions(n)
    for i, j in [(0,0), (1,0), (h//3, d-1), (h//5, d//2 + 11), (h-1, 17)]:
        if entry(n,j,i) != entry(n,m+2*i+1,h+j):
            raise ArithmeticError("Seed row disagrees with generator")
    print("Tower, intersection, selector and padding checks passed")


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--check"]:
        check()
    elif len(sys.argv) == 4:
        print(entry(*(int(x) for x in sys.argv[1:])))
    else:
        raise SystemExit("Use --check or N COLUMN ROW (zero-based)")

