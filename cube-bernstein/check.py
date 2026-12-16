"""Small independent checks. All complex arithmetic uses pairs of integers."""
from itertools import product
from math import prod
from random import Random


def add(u, v):
    return u[0]+v[0], u[1]+v[1]


def sub(u, v):
    return u[0]-v[0], u[1]-v[1]


def scale(a, u):
    return a*u[0], a*u[1]


def conj(u):
    return u[0], -u[1]


def mul(u, v):
    return u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0]


def sq(u):
    return u[0]**2+u[1]**2


def total(xs):
    a = b = 0
    for u, v in xs:
        a += u
        b += v
    return a, b


def norming(m, u):
    return scale(sq(u)**(m-1), u)


def lift(m, u):
    if m % 2:
        return scale(sq(u)**((m-1)//2), u)
    return scale(sq(u)**((m-2)//2), mul(u, u))


def edges():
    n = 0
    grid = list(product(range(-3, 4), repeat=2))
    for m, u, v in product(range(1, 13), grid, grid):
        w = mul(conj(sub(norming(m, u), norming(m, v))), sub(u, v))
        energy = sq(sub(lift(m, u), lift(m, v)))
        if m % 2:
            assert sq(w) <= 16*energy**2
        else:
            assert abs(w[1]) <= 2*energy
        n += 1
    return n


def check_product(weights, n, seed):
    rng = Random(seed)
    q = len(weights)
    den = sum(weights)
    grid = list(product(range(q), repeat=n))
    mass = {x: prod(weights[j] for j in x) for x in grid}

    def lap(u, x):
        # The unnormalized generator here is den times D.
        return total(scale(w, sub(u[x], u[x[:i]+(j,)+x[i+1:]]))
                     for i in range(n) for j, w in enumerate(weights))

    def integral(u):
        return total(scale(mass[x], u[x]) for x in grid)

    def mult(f, g):
        return {x: mul(conj(f[x]), g[x]) for x in grid}

    def apply(u):
        return {x: lap(u, x) for x in grid}

    def moment(m, u):
        return sum(mass[x]*sq(u[x])**m for x in grid)

    count = 0
    for d in range(1, n+1):
        for _ in range(5):
            f = {x: (0, 0) for x in grid}
            # Each summand is an independent table on at most d coordinates.
            for _ in range(11):
                idx = rng.sample(range(n), rng.randrange(d+1))
                tab = {z: (rng.randrange(-5, 6), rng.randrange(-5, 6))
                       for z in product(range(q), repeat=len(idx))}
                for x in grid:
                    f[x] = add(f[x], tab[tuple(x[i] for i in idx)])
            g = apply(f)
            for m in range(1, 8):
                j = {x: norming(m, f[x]) for x in grid}
                u = {x: lift(m, f[x]) for x in grid}
                E = integral(mult(u, apply(u)))
                B = integral(mult(j, g))
                F = moment(m, f)
                assert E[1] == 0 and 0 <= E[0] <= den*m*d*F
                if m % 2:
                    assert sq(B) <= 16*E[0]**2
                    assert moment(m, g) <= (den*16*m*d)**(2*m)*F
                else:
                    assert abs(B[1]) <= 2*E[0]
                count += 1
            # First coefficient of the length-four geometric sum in D.
            # Use scaled D so there is no rounding.
            powers = [f, g, apply(g), apply(apply(g))]
            for x in grid:
                def geom(w):
                    z = (1, 0)
                    acc = (0, 0)
                    for a in powers:
                        acc = add(acc, mul(z, a[x]))
                        z = mul(z, w)
                    return mul(conj(w), acc)
                assert total(geom(w) for w in [(1, 0), (0, 1), (-1, 0), (0, -1)]) == scale(4, g[x])
    return count


if __name__ == "__main__":
    print("edge comparisons", edges())
    for weights, n in [([1, 1], 6), ([1, 3], 5), ([2, 1, 5], 4)]:
        print("product moments", weights, n, check_product(weights, n, 391+n))

