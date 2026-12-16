"""Exact finite checks for the sharp-span draft. Python 3.10+ standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def bits(x):
    return x.bit_count()


def submasks(x):
    s = x
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & x


def parity(x):
    return bits(x) & 1


def support(columns):
    ans = {0}
    for v in columns:
        ans |= {w ^ v for w in ans}
    return ans


def mult(columns, x):
    acc = 0
    for i, v in enumerate(columns):
        if (x >> i) & 1:
            acc ^= v
    return acc


def transpose(columns, y):
    return sum(parity(v & y) << j for j, v in enumerate(columns))


def polynomials():
    # Adaptive first witness with a competing triangle and disjoint edges.
    # An alternating perturbation changes only the ninth moment.
    n, w, b = 9, 2, 2
    pts = range(1 << n)
    active = [s for s in pts if bits(s) <= b + w]
    for num, den, P in [(1, 3, 192), (2, 3, 96), (1, 2, 5)]:
        # q=num/den, p=1/P. The last row stresses the identities at larger p.
        prob = [num**bits(y)*(den-num)**(n-bits(y))+(-1)**bits(y) for y in pts]
        require(min(prob) >= 0 and sum(prob) == den**n, "Y law")
        for s in pts:
            moment = sum(prob[y] for y in pts if y & s == s)
            target = num**bits(s)*den**(n-bits(s))
            require(moment == target - (s == 511), "exactly 8-wise")
        # z_S multiplied by num^(b+w) keeps all evaluations integral.
        Z = [[(den-num)**bits(s & y) * (-num)**bits(s & ~y)
              * num**(b+w-bits(s)) for s in active] for y in pts]
        for mask in range(8):
            family = [e for i, e in enumerate([3,5,6]) if mask >> i & 1] + [24,96,384]
            coefficients = [0]*len(pts)
            inverted = [0]*len(pts)
            misses = []
            for u in pts:
                t = next((e for e in family if e & u == e), None)
                if t is None:
                    misses.append(u)
                    continue
                # Direct witness products, in units of 1/P^n.
                outside = 511 ^ t
                for ext in submasks(outside):
                    if bits(ext) > b:
                        continue
                    missing = bits(ext & ~u)
                    val = (-1)**missing * (P-1)**(n-bits(u)-missing)
                    for inside in submasks(t):
                        coefficients[ext | inside] += val
                # Recompute after inversion, keeping the full eta_S.
                for s in active:
                    threshold = bits(s)-b
                    a = 0
                    for h in submasks(s & t):
                        k = bits(h)
                        a += sum((-1)**(k-i)*comb(k,i)
                                 for i in range(max(threshold,0), k+1))
                    missing = bits(s & ~u)
                    inverted[s] += a*(-1)**missing*(P-1)**(n-bits(u)-missing)
            require(inverted == coefficients, "full-product inversion")
            eps = Q(sum((P-1)**(n-bits(u)) for u in misses), P**n)
            require(Q(coefficients[0],P**n) == 1-eps, "constant")
            second = eps**2
            for j in range(1,b+w+1):
                level = Q(sum(coefficients[s]**2 for s in active if bits(s)==j), P**(2*n))
                bound = (eps if j <= b else 2**(j+3*w))*Q(1,P-1)**j
                require(level <= bound, "Bessel estimate")
                second += Q(den-num,num)**j*level
            scale = P**n*num**(b+w)
            values = [sum(coefficients[s]*z for s,z in zip(active,row)) for row in Z]
            require(all(values[y]==0 for y in misses), "zero on every miss")
            direct = Q(sum(prob[y]*(scale-values[y])**2 for y in pts),den**n*scale**2)
            require(direct == second >= Q(sum(prob[y] for y in misses),den**n),
                    "second moment under the perturbed law")
    print("24 biased and fair cases: pointwise zeros, inversion, level bounds, exact second moments")


def winners():
    # First satisfied among descending scores, with repeated terms and ties.
    terms = [3, 24, 9, 5, 6, 8, 3, 4, 1, 2, 0]
    for offset in range(32):
        for columns in [(7,13,22), (2,2,7), (0,0,1), (19,17,30)]:
            y = [offset ^ mult(columns,x) for x in range(8)]
            first = [next(i for i,t in enumerate(terms) if u & t == t) for u in y]
            indices = sorted(set(first))
            representatives = [y[first.index(i)] for i in indices]
            evaluation = [sum((u & terms[i] == terms[i]) << j
                              for j,u in enumerate(representatives)) for i in indices]
            require(all(row >> j == 1 for j,row in enumerate(evaluation)), "triangular winners")
            require(len(support(evaluation))==2**len(indices) <= 2**7, "winner rank")
    print("128 affine images: winner order and rank, including degenerate maps")


def embedding():
    m, d = 3, 2
    C = [sum(parity(x & (1<<j)) << (x-1) for x in range(1,8)) for j in range(m)]
    h = 7
    cm = [mult(C,x) for x in range(1<<m)]
    require(all(x & y for x in cm[1:] for y in cm[1:]), "intersecting code")
    B = [transpose(C[:d], 1<<i) for i in range(h)]
    nseeds = 1<<h
    tables = [[mult(B,s & z) for z in cm] for s in range(nseeds)]
    for x in range(1,1<<m):
        require(set(Counter(row[x] for row in tables).values()) == {nseeds//4}, "hash uniformity")
    for x,y in combinations(range(1<<m),2):
        require(sum(row[x]==row[y] for row in tables)==nseeds//4, "pair collision")
    # Brute-force the span in the full ambient space, independent of the equation test.
    for s, row in enumerate(tables):
        second = [(1<<i) ^ (((s>>i)&1)*B[i] << h) for i in range(h)]
        for u in range(1<<d):
            third = [(1<<(h+d+j)) ^ ((u & (1<<j))<<h) for j in range(d)]
            for enabled in range(1<<m):
                cols = [c for i,c in enumerate(C) if enabled>>i&1]+second+third
                target = ((1<<d)-1)<<(h+d)
                require((target in support(cols)) == any(row[x]==u for x in submasks(enabled)),
                        "pinned span")
    print("4,096 pinned span instances: direct subset sums, uniform hashes and target collisions")


def planted_samples():
    # Keep one data bit in reserve and one surplus pair in the large
    # matrix. Enumerate the fibers before projecting out the surplus.
    m0, a = 2, 1
    C = [sum(parity(x & (1<<j)) << (x-1) for x in range(1,8)) for j in range(3)]
    h = 7
    B = [transpose(C[:2], 1<<i) for i in range(h)]
    target = 3 << (h+2)
    xs = [1<<j for j in range(m0)]
    samples = Counter()
    z = Counter()
    for s in range(1<<h):
        cols = [mult(B, s & c) & 1 for c in C[:m0]]
        second = [(1<<i) ^ (((s>>i)&1)*B[i] << h) for i in range(h)]
        for x in xs:
            samples[s, mult(cols, x)] += 1
        for u in range(2):
            pinned = second + [(1<<(h+2)) ^ (u<<h), 1<<(h+3), (1<<(h+3)) ^ (1<<(h+1))]
            z[s,u] = sum(mult(cols,x) == u for x in xs)
            for data in range(1<<m0):
                enabled = pinned + [c for i,c in enumerate(C[:m0]) if data>>i&1]
                accept = target in support(enabled)
                require(accept == (u in support([c for i,c in enumerate(cols) if data>>i&1])),
                        "discarded selector coordinates")
                if data in xs and mult(cols,data) == u:
                    require(accept, "planted positive")
                if u and data == sum((c == 0)<<i for i,c in enumerate(cols)):
                    require(not accept, "affine negative")
    require(samples == z and target not in support([]), "planted law and zero fallback")
    require(sum((n-1)**2 for n in z.values()) <= len(z), "planted weights variance")
    by_subset = Counter()
    for draws in product(range(4), repeat=4):
        order = list(dict.fromkeys(draws))
        if len(order) >= 2:
            by_subset[tuple(sorted(order[:2]))] += 1
    require(len(by_subset)==6 and set(by_subset.values())=={42}, "distinct draw symmetry")
    print("Planted weights, direct quotient spans, labeled samples and fixed-budget subset sampling")


def sparse():
    # W = {z: z0+z1+z2+z3=0}, I={0,1,2}, J={0,1}, K={0}.
    # P has three rows. C=P E_J, first column P E_K.
    H = [15]
    E = [9,10]
    P = [5,6,3,0]
    C = [mult(P,x) for x in E]
    require(all(a & b for a in support(C)-{0} for b in support(C)-{0}), "small overlap")
    aux = support(H+[2,4])
    require(aux == {u for u in range(16) if not parity(u & E[0])}, "annihilator identity")
    # Enable any of the four possible states of each pair, not just pins.
    for data in range(4):
        zs = [z for z in range(16) if not parity(z & H[0]) and (z & 7) & ~data == 0]
        for a0,a1 in product(range(8),repeat=2):
            for b0,b1 in product(range(2),repeat=2):
                full = any(
                    mult(P,z)==(lo ^ hi) and (transpose(P,hi)^u) in aux
                    for z in zs for lo in submasks(a0) for hi in submasks(a1)
                    for u in submasks(b1) if (1-u) <= b0)
                reduced = any(
                    mult(C,x)==(lo ^ hi) and parity(C[0] & hi)==u
                    for x in submasks(data) for lo in submasks(a0) for hi in submasks(a1)
                    for u in submasks(b1) if (1-u) <= b0)
                require(full == reduced, "sparse restriction")
    for enabled in range(1<<len(C)):
        cols = [c for j,c in enumerate(C) if enabled>>j&1]
        for target in range(8):
            dual = any(parity(target & y) and all(not parity(c & y) for c in cols)
                       for y in range(8))
            require(dual != (target in support(cols)), "primal/dual split")
    print("1,024 sparse restrictions including both/neither selector choices; primal-dual split")


def constants():
    for ell in (8,9,10,16,24,64,100,200):
        L = 1<<ell
        m, d, a = (1<<34)*L**2, 4*L*(34+2*ell), 32*L
        require(m//(4*a)==(1<<27)*L and a*a<=m and d<=m, "data dimensions")
        require(512*m == 1<<(43+2*ell), "padding scale")
        require(32*d<=m and 8*a*4<=m, "shared matrix and shortage bound")
        A = L//256
        require(98*A+101<=L and 4*(4*A+1)>=2*A+5, "fourth-power budget")
        for large in [m, 2*m]:
            width = lambda n: 1 << (n.bit_length()-1).bit_length()
            outer, inner = width(large), width(width(large))
            require(large % outer == 0 and outer % inner == 0, "nested dyadic widths")
            require((2*large//outer)*(2*outer//inner)*(8*inner)==32*large,
                    "exact encoder length")
        for k in [1<<j for j in range(1,max(2,ell-7))]:
            t = L//(32*k)
            A = L//256 if k==2 else L//(256*k)
            require(t*k==L//32 and 4*(t+1)>=A+4, "loss")
            require(16*t+17*A+85<=L, "gain")
            require(2*(k*t+L//2)<=2*L and 3+ell+L<=2*L, "hitting inputs")
    for s in range(1,100):
        price = Q(1,64)**(s//2+1)
        loss = price*(1 << s)
        assert loss <= Q(1,4)**s/8
        potential = lambda cap: (1-Q(1,2)**cap)/8
        require(potential(s//2) + loss*2**s <= potential(s), "retry estimate")
    require(2*Q(1,8)+2*Q(1,4)<1, "transfer tail")
    require(4*Q(3,4)**8<1, "intersecting code union bound")
    # ln(2)<7/10, e<11/4. These rational comparisons suffice for both
    # probabilistic existence arguments without building a huge graph.
    q = 2**24
    D = q*q
    lam, eps = Q(1,128), Q(1,272)
    require(q*eps**2/2 > 97*Q(7,10), "Cayley tail")
    require(lam**2+2*eps+eps**2 < lam, "zig-zag norm")
    require((10*Q(11,4))**64 < 2**310, "local code distance")
    require((Q(1,10)-lam)/10 > lam, "second mixing graph")
    for ell in (43, 50, 55, 96, 142, 240):
        m = 1 << ell
        h = 32*m
        for vertices in [h//D,h]:
            base = vertices
            while base>D**2:
                require(base % (D**2)==0, "dyadic recursion")
                base //= D**2
            require(1<=base<=D**2 and base.bit_count()==1, "dyadic base")
        checks, p = 31*h//32, 3*D*h
        require(h-checks==m and 2*(h//D)*(31*D//64)==checks, "code dimension")
        cols, rows = 4*h+2*p+checks, p+2*h+checks
        nnz = 2*checks*D+8*D*h+2*p+4*h
        n = 3*cols+rows+2*nnz+rows
        require(cols<7*D*h and rows<4*D*h and nnz<17*D*h, "sparsity")
        require(6*D*h<=n<64*D*h==(1<<59)*m, "sparse total variables")
    print("Integer parameter checks, including L=256 and larger gate arities")


if __name__ == "__main__":
    polynomials()
    winners()
    embedding()
    planted_samples()
    sparse()
    constants()
