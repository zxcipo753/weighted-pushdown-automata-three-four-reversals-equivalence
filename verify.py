"""Exact word-series identities and finite coefficient comparisons.

The tests cover affine quotients, polynomial weights, nested splits
through seven peaks, inverse paths, shifted suffixes and repeated restarts.
The binary examples over F_p(s) check explicit families of derivatives.
Counts describe comparisons or loop iterations. Normalization and aggregation
checks measure internal consistency. The suite does not search for certificates.
"""
from functools import lru_cache
from itertools import product
from math import comb
from collections import defaultdict

ABC = "ab"
p = 5


def trim(x):
    x = list(x)
    while x and not x[-1]:
        x.pop()
    return tuple(x)


def mulpoly(x, y):
    z = [0] * (len(x) + len(y))
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i+j] = (z[i+j] + a*b) % p
    return trim(z)


def divpoly(x, y):
    assert y
    t = list(x)
    q = [0] * max(0, len(x)-len(y)+1)
    inv = pow(y[-1], -1, p)
    while len(t) >= len(y):
        i = len(t)-len(y)
        q[i] = t[-1]*inv % p
        for j, b in enumerate(y):
            t[i+j] = (t[i+j]-q[i]*b) % p
        while t and not t[-1]:
            t.pop()
    return trim(q), tuple(t)


class K:
    """Prime field rational functions, low degree first."""
    __slots__ = ("n", "d")

    def __init__(self, n=0, d=(1,)):
        if isinstance(n, K):
            self.n, self.d = n.n, n.d
            return
        if isinstance(n, int):
            n = trim((n % p,))
        if not d:
            raise ZeroDivisionError
        if not n:
            self.n, self.d = (), (1,)
            return
        if d != (1,):
            a, b = n, d
            while b:
                a, b = b, divpoly(a, b)[1]
            n, d = divpoly(n, a)[0], divpoly(d, a)[0]
            inv = (pow(d[-1], -1, p),)
            n, d = mulpoly(n, inv), mulpoly(d, inv)
        self.n, self.d = n, d

    def __bool__(self):
        return bool(self.n)

    def __eq__(self, other):
        b = K(other)
        return self.n == b.n and self.d == b.d

    def __neg__(self):
        return K(tuple(-v % p for v in self.n), self.d)

    def __add__(self, other):
        b = K(other)
        x, y = mulpoly(self.n, b.d), mulpoly(b.n, self.d)
        z = list(x) + [0] * max(0, len(y)-len(x))
        for i, a in enumerate(y):
            z[i] = (z[i] + a) % p
        return K(trim(z), mulpoly(self.d, b.d))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-K(other))

    def __rsub__(self, other):
        return K(other) + (-self)

    def __mul__(self, other):
        if isinstance(other, Reg):
            return other.scale(self)
        b = K(other)
        return K(mulpoly(self.n, b.n), mulpoly(self.d, b.d))

    __rmul__ = __mul__

    def inv(self):
        return K(self.d, self.n)


def dot(a, b):
    assert len(a) == len(b)
    return sum((x*y for x, y in zip(a, b) if x and y), K())


def row(a, M):
    return [dot(a, col) for col in zip(*M)]


def unit(n, i):
    return [K(int(i == j)) for j in range(n)]


def array(m, n):
    return [[K() for _ in range(n)] for _ in range(m)]


def solve(A, b):
    """Field system with one right side."""
    rows = [r[:] + [v] for r, v in zip(A, b)]
    for i in range(len(b)):
        j = next(j for j in range(i, len(b)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        inv = rows[i][i].inv()
        rows[i] = [inv*x for x in rows[i]]
        for j, r in enumerate(rows):
            if j != i and r[i]:
                rows[j] = [x-r[i]*y for x, y in zip(r, rows[i])]
    return [r[-1] for r in rows]


def reachable(l, M, r):
    """Use an echelon basis of reachable rows, without a rank oracle."""
    basis, piv = [], []

    def coords(v):
        v = v[:]
        q = []
        for b, i in zip(basis, piv):
            t = v[i]
            q.append(t)
            if t:
                v = [x-t*y for x, y in zip(v, b)]
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            t = v[i]
            q.append(t)
            basis.append([t.inv()*x for x in v])
            piv.append(i)
        return q

    start = coords(l)
    T = {a: [] for a in ABC}
    for b in basis:
        for a in ABC:
            T[a].append(coords(row(b, M[a])))
    for v in [start] + T["a"] + T["b"]:
        v.extend([K()]*(len(basis)-len(v)))
    return start, T, [dot(b, r) for b in basis]


def reverse(l, M, r):
    return r, {a: [list(v) for v in zip(*M[a])] for a in ABC}, l


class Reg:
    """Regular series as reduced linear representations."""
    def __init__(self, l, M, r):
        l, M, r = reachable(l, M, r)
        self.l, self.M, self.r = reverse(*reachable(*reverse(l, M, r)))
        self.e = dot(self.l, self.r)
        self.n = len(self.r)

    def __bool__(self):
        return bool(self.n)

    def D(self, a):
        return Reg(row(self.l, self.M[a]), self.M, self.r)

    def R(self, a):
        return Reg(self.l, self.M, [dot(v, self.r) for v in self.M[a]])

    def scale(self, t):
        if not t or not self:
            return zero
        if t == 1:
            return self
        return Reg([x*t for x in self.l], self.M, self.r)

    def __neg__(self):
        return self.scale(K(-1))

    def __add__(self, g):
        if not self or not g:
            return self if self else g
        M = {a: [u+[K()]*g.n for u in self.M[a]] +
                [[K()]*self.n+v for v in g.M[a]] for a in ABC}
        return Reg(self.l+g.l, M, self.r+g.r)

    def __sub__(self, g):
        return self + (-g)

    def __mul__(self, g):
        if not self or not g:
            return zero
        M = {}
        for a in ABC:
            jump = row(g.l, g.M[a])
            M[a] = [u+[x*y for y in jump] for x, u in zip(self.r, self.M[a])]
            M[a] += [[K()]*self.n+v for v in g.M[a]]
        return Reg(self.l+[K()]*g.n, M, [x*g.e for x in self.r]+g.r)

    def inv(self):
        c = self.e.inv()
        M = {}
        for a in ABC:
            u = [-c*t for t in row(self.l, self.M[a])]
            M[a] = [[K()]+u]+[[K()]+[x+t*y for x, y in zip(v, u)]
                               for v, t in zip(self.M[a], self.r)]
        return Reg(unit(self.n+1, 0), M, [c]+[x*c for x in self.r])


def literal(w):
    M = {a: array(len(w)+1, len(w)+1) for a in ABC}
    for i, a in enumerate(w):
        M[a][i][i+1] = K(1)
    return Reg(unit(len(w)+1, 0), M, unit(len(w)+1, len(w)))


def letter_test(system, tests):
    """Affine elimination. Tests are (regular constant, regular column)."""
    x, A, b = system
    while True:
        if any(d and not any(L) for d, L in tests):
            return False
        tests = [(d, L) for d, L in tests if any(L)]
        if not tests:
            return True
        f, Q = tests[0]
        # Pick a shortest witness by breadth first search of right quotients.
        queue = [(f, Q)]
        for f, Q in queue:
            if any(u.e for u in Q):
                break
            for a in ABC:
                V = [v.R(a) for v in Q]
                if any(V):
                    queue.append((f.R(a), V))
        j = next(i for i, u in enumerate(Q) if u.e)
        inv = Q[j].inv()
        keep = [i for i in range(len(x)) if i != j]
        d0 = -(f*inv)
        L0 = [-(Q[i]*inv) for i in keep]
        if d0.e + dot([x[i] for i in keep], [u.e for u in L0]) != x[j]:
            return False

        def sub(d, L):
            return (d+d0*L[j], [L[i]+u*L[j] for i, u in zip(keep, L0)])

        new = [sub(d, L) for d, L in tests]
        aa, bb = {}, {}
        for a in ABC:
            d = f.D(a)+sum((t*u.D(a) for t, u in zip(x, Q)), zero)
            d = d+sum((y*z for y, z in zip(b[a], Q)), zero)
            L = [sum((y*z for y, z in zip(v, Q)), zero) for v in A[a]]
            new.append(sub(d, L))
            pairs = [sub(b[a][i], [v[i] for v in A[a]]) for i in keep]
            bb[a] = [d for d, _ in pairs]
            aa[a] = [[L[k] for _, L in pairs] for k in range(len(keep))]
        x, A, b = [x[i] for i in keep], aa, bb
        tests = new


def weighted(system, weight):
    """Weighted quotient equations, with a common final state column.

    Returns regular constants and right coefficient columns for all weighted
    quotients, scalar empty test data and weights for boundary corrections.
    """
    x, A, b = system
    l, M, r = weight.l, weight.M, weight.r
    n, d = len(x), len(l)
    assert d
    # U_j(f) = sum_w (M_w r)_j D_w f for regular f.
    @lru_cache(None)
    def regU(f, idx=-1):
        end = r if idx < 0 else unit(d, idx)
        if not f:
            return [zero]*d
        m = f.n
        # Each block U_j is sum_w (M_w end)_j T_w.
        # Taking the first letter puts T_a on the LEFT of the next block.
        W = [unit(d*m, i) for i in range(d*m)]
        for j, t, a, k, u in product(range(d), range(m), ABC, range(d), range(m)):
            W[j*m+t][k*m+u] -= M[a][j][k]*f.M[a][t][u]
        y = [solve(W, [c*bit for c in end for bit in unit(m, t)]) for t in range(m)]
        return [Reg([dot(f.l, col[j*m:(j+1)*m]) for col in y], f.M, f.r)
                for j in range(d)]

    # K is immutable, but deliberately not hashed. Index final columns instead.
    @lru_cache(None)
    def ev(f):
        return [[regU(f, j)[i].e for j in range(d)] for i in range(d)]

    count = n*d*d
    W = [unit(count, i) for i in range(count)]
    rhs = [K()]*count

    def pos(i, j, k):
        return (i*d+j)*d+k

    for i, j, k in product(range(n), range(d), range(d)):
        z = pos(i, j, k)
        rhs[z] = x[i] if j == k else K()
        for a, h in product(ABC, range(d)):
            w = M[a][j][h]
            if w:
                rhs[z] += w*ev(b[a][i])[h][k]
                for t, u in product(range(n), range(d)):
                    if A[a][t][i]:
                        W[z][pos(t, h, u)] -= w*ev(A[a][t][i])[u][k]
    y = solve(W, rhs)
    C = [[[y[pos(i, j, k)] for k in range(d)] for j in range(d)] for i in range(n)]
    # P_(i,j) = force_(i,j) + sum_t P_t T_(t,(i,j)).
    # Each force is [regular part, coefficients of H].
    size = n*d
    T = [[zero]*size for _ in range(size)]
    force = [[zero]*(n+1) for _ in range(size)]
    for i, j in product(range(n), range(d)):
        z = i*d+j
        force[z][i+1] = r[j]*one
        for a, h in product(ABC, range(d)):
            w = M[a][j][h]
            if not w:
                continue
            force[z][0] += w*regU(b[a][i])[h]
            for t in range(n):
                g = A[a][t][i]
                if not g:
                    continue
                T[t*d+h][z] += w*g
                for u in range(d):
                    c = w*C[t][h][u]
                    if c:
                        force[z][0] += c*(regU(g)[u]-r[u]*g)

    # Row elimination over regular series. Retain outputs using back substitution.
    E = [[(one if i == j else zero)-T[i][j] for j in range(size)]
         for i in range(size)]
    perm = list(range(size))
    for i in range(size):
        k = next(j for j in range(i, size) if E[j][i].e)
        E[i], E[k] = E[k], E[i]
        perm[i], perm[k] = perm[k], perm[i]
        u = E[i][i].inv()
        for j in range(size):
            E[j][i] = E[j][i]*u
        force[i] = [v*u for v in force[i]]
        for j in range(size):
            if j == i or not E[i][j]:
                continue
            u = E[i][j]
            force[j] = [x-y*u for x, y in zip(force[j], force[i])]
            for k in range(size):
                E[k][j] -= E[k][i]*u
    P = [None]*size
    for i, j in enumerate(perm):
        P[j] = force[i]

    def combine(i, start, proper):
        out = [zero]*(n+1)
        for j, w in enumerate(start):
            if w:
                out = [g+w*v for g, v in zip(out, P[i*d+j])]
        if proper:
            out[i+1] -= dot(start, r)*one
        return out
    return C, combine


def check_weight(system, pairs, extra, weight, empty):
    """Test a weighted prefix sum of F, or its empty coefficient alone.

    pairs lists (scalar, head index, tail index), extra is a scalar row.
    A failure of the coordinate check rejects this certificate.
    """
    if not weight:
        return True
    x, A, b = system
    C, get = weighted(system, weight)
    l, r = weight.l, weight.r
    n = len(x)
    if empty:
        v = sum((t*dot(row(l, m), r) for m, t in zip(C, extra)), K())
        v += sum((t*dot(row(row(l, C[i]), C[j]), r) for t, i, j in pairs), K())
        return not v
    acc = [zero]*(n+1)
    heads = {}

    def plus(a, t, c):
        return [v+t*u for v, u in zip(a, c)]

    for i, t in enumerate(extra):
        if t:
            acc = plus(acc, t, get(i, l, False))
    for t, i, j in pairs:
        heads[j] = plus(heads.get(j, [zero]*(n+1)), t, get(i, l, False))
        acc = plus(acc, t, get(j, row(l, C[i]), True))
    # Realize a regular left multiplier L H_j by adding one variable per state.
    x = list(x)
    A = {a: [v[:] for v in A[a]] for a in ABC}
    b = {a: b[a][:] for a in ABC}
    for j, expr in heads.items():
        if any(expr[1:]):
            return False
        L = expr[0]
        if not L:
            continue
        old = len(x)
        x += [v*x[j] for v in L.r]
        acc += [v*one for v in L.l]
        for a in ABC:
            for k in range(old):
                A[a][k] += [v*A[a][k][j] for v in L.r]
            b[a] += [v*b[a][j] for v in L.r]
            for v in zip(*L.M[a]):
                A[a].append([zero]*old+[w*one for w in v])
    return letter_test((x, A, b), [(acc[0], acc[1:])])


def family(prefix, loop, suffix, shift=0):
    # Forward matrix words p h^(n+shift) r use reversed input words.
    return (literal(suffix[::-1]) *
            (one-s*literal(loop[::-1])).inv() *
            literal((prefix+loop*shift)[::-1]))


def resonance_system(width):
    """P=1+a P b^width, Q=1+D Q a, D=-b^width/(1-b^width).
    Z=PQ is specified independently by the linear recursion from the two-peak example.
    Coordinates are P, Q, Z, and the residuals D_b^i Q, 1<=i<width.
    """
    n = 2+width
    x = [K(1)]*3+[K()]*(width-1)
    A = {c: [[zero]*n for _ in range(n)] for c in ABC}
    b = {c: [zero]*n for c in ABC}
    a, w = literal("a"), literal("b"*width)
    A["a"][0][0] = w
    # D_b^width Q = Q - 1 - Q a.
    chain = [1]+list(range(3, n))
    for i, j in zip(chain, chain[1:]):
        A["b"][j][i] = one
    A["b"][1][chain[-1]] = one-a
    b["b"][chain[-1]] = -one
    # Z(1-a)=aZ+P-aP+Q(1-a)-1
    star = (one-a).inv()
    A["a"][2][2] = star
    A["a"][0][2] = (w-one)*star
    for i in range(n):
        A["b"][i][2] = A["b"][i][1]
    b["b"][2] = b["b"][1]
    return x, A, b


def check_infinite():
    # A pair certificate on the concrete comparisons.
    # f_n = D_(a^n) F.  D_a f_n = f_(n+1) by syntax.
    # D_b f_n = 0 and f_n(e)=0 are checked over F_p(s).
    # The input words are reversed by family(). Check the orientation
    # on the weight itself, since the zero series alone cannot detect it.
    ab = family("", "ba", "")
    assert ab.D("a").D("b").e == s
    assert ab.D("b").D("a").e == 0
    tests = 2
    for width in (1, 2):
        sy = resonance_system(width)
        pairs = [(K(1), 0, 1)]
        extra = [K(), K(), K(-1)]+[K()]*(width-1)
        assert check_weight(sy, pairs, extra, family("", "a", ""), True)
        assert check_weight(sy, pairs, extra, family("b", "a", ""), False)
        # Force a nonempty discrepancy, invisible on the all-a axis.
        bad = extra[:]
        bad[1] += K(1)
        bad[0] -= K(1)
        assert check_weight(sy, pairs, bad, family("", "a", ""), True)
        assert not check_weight(sy, pairs, bad, family("b", "a", ""), False)
        # Check both orders of the two-letter input block.
        assert check_weight(sy, pairs, extra, ab, True)
        assert check_weight(sy, pairs, extra, family("", "ab", ""), True)
        tests += 6
    return tests


def setup(mod):
    global p, s, zero, one
    p = mod
    s = K((0, 1))
    zero = Reg([], {a: [] for a in ABC}, [])
    one = literal("")


def coupled_system():
    """Add H=b P b, U=Q b and V=Z+b (D_a Z) b, using width 1."""
    x, A, b = resonance_system(1)
    w = literal("b")
    x += [K(), K(), K(1)]
    for a in ABC:
        A[a] = [r+[zero]*3 for r in A[a]]+[[zero]*6 for _ in range(3)]
        b[a] += [zero]*3
        for i in range(3):
            A[a][i][4] = A[a][i][1]*w
            A[a][i][5] = A[a][i][2]
            if a == "b":
                A[a][i][5] += A["a"][i][2]*w
        b[a][4] = b[a][1]*w+(one if a == "b" else zero)
        b[a][5] = b[a][2]+(b["a"][2]*w if a == "b" else zero)
    A["b"][0][3] = w
    return x, A, b


def coupled_certificate():
    # The two group indices have input words a^n and ba^n.  Prepending
    # the matrix letter b to a positive power kills the head coordinates.
    # Its relation d(y)=y leaves one base derivative per group to check.
    sy = coupled_system()
    pairs = [(K(1), 0, 1), (K(1), 3, 4)]
    extra = [K()]*5+[K(-1)]
    for end in ("", "b"):
        w = family("", "a", end)
        assert check_weight(sy, pairs, extra, w, True)
        # Shift normalization, including the unary family of check_infinite.
        assert not (w*literal("a")-family("", "a", end, 1))
        assert check_weight(sy, pairs, extra, family("b", "a", end, 1), False)
    # Unit normalization. Neither normalization contributes to the count.
    assert not (literal("b")-literal("")*literal("b"))
    assert check_weight(sy, pairs, extra, literal("bb"), False)
    # Dropping the second cut term breaks the initial derivative at bb.
    assert not check_weight(sy, pairs[:1], extra, literal("bb"), False)
    return 6  # Four family tests and two tests at bb.


def words(limit):
    for n in range(limit+1):
        yield from map("".join, product(ABC, repeat=n))


def cuts(w):
    for i in range(len(w)+1):
        yield w[:i], w[i:]


def direct(width):
    """Direct integers, independent of the rational-function implementation."""
    def P(w):
        n, r = divmod(len(w), width+1)
        return int(not r and w == "a"*n+"b"*(n*width))

    @lru_cache(None)
    def Q(w):
        if not w:
            return 1
        if w[-1] != "a":
            return 0
        return -sum(Q(w[j:-1]) for j in range(width, len(w), width)
                    if w.startswith("b"*j))

    @lru_cache(None)
    def Z(w):
        z = P(w)+Q(w)-int(not w)
        if w.startswith("a"):
            z += Z(w[1:])-P(w[1:])
        if w.endswith("a"):
            z += Z(w[:-1])-Q(w[:-1])
        return z

    def H(w):
        return int(len(w) >= 2 and w.startswith("b") and w.endswith("b")
                   and P(w[1:-1]))

    def U(w):
        return int(w.endswith("b"))*Q(w[:-1])

    def V(w):
        return Z(w)+(Z("a"+w[1:-1]) if len(w) >= 2 and w[0] == w[-1] == "b" else 0)
    return P, Q, Z, H, U, V


def direct_checks():
    n = 0
    for width in (1, 2):
        P, Q, Z, H, U, V = direct(width)
        for w in words(10):
            assert Z(w) == sum(P(x)*Q(y) for x, y in cuts(w))
            if width == 1:
                assert V(w) == Z(w)+sum(H(x)*U(y) for x, y in cuts(w))
            n += 1
    return n


def affine_coefficients():
    # Verify affine equations on direct integer series. Use exact coefficients
    # of regular multipliers, including their nonzero constant terms.
    n = 0
    for width in (1, 2):
        f = direct(width)
        if width == 1:
            sy = coupled_system()
        else:
            sy = resonance_system(2)
            f = f[:3]+(lambda w: f[1]("b"+w),)
        x, A, b = sy

        @lru_cache(None)
        def coeff(g, w):
            state = g.l
            for c in w:
                state = row(state, g.M[c])
            return dot(state, g.r)
        for j in range(len(x)):
            assert x[j] == f[j]("")
            for c, w in product(ABC, words(5)):
                val = coeff(b[c][j], w)
                for i in range(len(f)):
                    if A[c][i][j]:
                        val += sum((f[i](u)*coeff(A[c][i][j], v)
                                    for u, v in cuts(w)), K())
                assert val == f[j](c+w)
                n += 1
    return n


def poly_prod(f, g):
    ans = defaultdict(int)
    for v, c in f.items():
        for w, d in g.items():
            ans[v+w] += c*d
    return {k: v for k, v in ans.items() if v}


def suffix_checks():
    """Compare direct cuts with successive right residuals of Z, then test products."""
    P, Q, Z, _, _, _ = direct(2)

    def E(v, w):
        return sum(P(x)*Q(y+v[::-1]) for x, y in cuts(w))

    @lru_cache(None)
    def T(w, t):
        # Start from the independent recursion for Z. In the step from
        # R_u Q to R_(a u) Q, subtract the cut just after the new letter.
        if not t:
            return Z(w)
        a, u = t[0], t[1:]
        return T(w+a, u) - P(w+a)*Q(u)

    n = 0
    for w, v in product(words(4), repeat=2):
        assert E(v, w) == T(w, v[::-1])
        left = sum(P(v+x)*Q(y) for x, y in cuts(w))
        left += sum(P(t)*Q(u+w) for t, u in cuts(v) if u)
        assert left == Z(v+w)
        n += 1
    assert T("", "bba") == -1 and T("", "abb") == 0
    A = {"a": (1, 2, -1, 3), "b": (2, 1, 3, 0)}

    def mm(a, b):
        x, y, z, t = a
        r, u, v, w = b
        return x*r+y*v, x*u+y*w, z*r+t*v, z*u+t*w

    @lru_cache(None)
    def M(w):
        return (1, 0, 0, 1) if not w else mm(M(w[:-1]), A[w[-1]])
    assert M("ab") != M("ba")

    def V(f, k, w):
        vals = [0]*4
        for u in map("".join, product(ABC, repeat=k)):
            for i, t in enumerate(M(u)):
                vals[i] += t*f(w+u)
        return tuple(vals)
    for k, w in product(range(5), words(4)):
        rhs = [0]*4
        for a, b in cuts(w):
            for i, t in enumerate(V(Q, k, b)):
                rhs[i] += P(a)*t
        for j in range(1, k+1):
            for i, t in enumerate(mm(V(P, j, w), V(Q, k-j, ""))):
                rhs[i] += t
        assert tuple(rhs) == V(Z, k, w)
        n += 1
    return n


def polynomial_probe(c):
    """Compare the reversed automaton with v P^k for P = c + c a + ab - ba.

    Modulo two, c=2 cancels both short terms. With c=1 the empty block
    and both positive block lengths survive in every field tested.
    """
    P = {"": c, "a": c, "ab": 1, "ba": -1}
    v = "abb"
    num = sum((s*(K(t)*literal(w[::-1])) for w, t in P.items()), zero)
    weight = (one-num).inv()*literal(v[::-1])
    orders = 6
    expected = {w: [] for w in words(8)}
    Q = {v: 1}
    for k in range(orders):
        if k:
            Q = poly_prod(Q, P)
        for w, terms in expected.items():
            terms.append(Q.get(w[::-1], 0) % p)
    for w, terms in expected.items():
        l = weight.l
        for a in w:
            l = row(l, weight.M[a])
        x = dot(l, weight.r)
        assert x.d[0]
        assert trim(mulpoly(terms, x.d)[:orders]) == trim(x.n[:orders])
    return len(expected)


def cyclic_checks():
    """Compare twelve powers of ab-ba at all three phases of a cycle."""
    d = 3
    M = {"a": (1, 0, 1), "b": (0, 1, 1)}

    def cyc(poly, i):
        out = defaultdict(int)
        for w, c in poly.items():
            for j, a in enumerate(w):
                c *= M[a][(j+i) % d]
            out[len(w)] += c
        return {n: t % p for n, t in out.items() if t % p}
    B = {"ab": 1, "ba": -1}
    S = {"": 1}
    g = [cyc(B, i)[2] for i in range(d)]
    assert all(g)
    expected = [1]*d
    comparisons = 0
    for k in range(1, 13):
        S = poly_prod(S, B)
        for i in range(d):
            expected[i] *= g[(i+2*(k-1)) % d]
            assert cyc(S, i) == {2*k: expected[i] % p}
            comparisons += 1
    return comparisons


def matrix_unit_checks():
    """Check u^2 = v^2 = 0 and uvu = u for two matrix units.

    Individual nilpotence allows arbitrarily long nonzero products here.
    """
    def mult(A, B):
        return tuple(tuple(sum(x*y for x, y in zip(r, c)) % p
                           for c in zip(*B)) for r in A)
    u, v = ((0, 1), (0, 0)), ((0, 0), (1, 0))
    assert mult(u, u) == mult(v, v) == ((0, 0), (0, 0))
    assert mult(mult(u, v), u) == u
    return 2


# Three peaks. The forcing is T=b P P, and H=T+a H W.
# J=aJ+Ja+H-aH+TQ-TQa-T is specified without using H Q.
# F=H Q-J is checked after the entire a^n b family of erasures.
def with_left_multiplier(system, j, g):
    """Adjoin linear coordinates for g H_j. Return system and column for it."""
    x, A, b = system
    old = len(x)
    x = list(x) + [v*x[j] for v in g.r]
    new_A, new_b = {}, {}
    for a in ABC:
        new_A[a] = [u[:] + [v*u[j] for v in g.r] for u in A[a]]
        new_A[a].extend([zero]*old+[v*one for v in col] for col in zip(*g.M[a]))
        new_b[a] = list(b[a])+[v*b[a][j] for v in g.r]
    return (x, new_A, new_b), [zero]*old + [v*one for v in g.l]


def wrapped_infinite(width):
    """Two letter-system identities and two negative controls per width."""
    W, a = literal('b'*width), literal('a')
    R = (one-s*W).inv()
    # Resolvent normalization only, excluded from the count.
    assert not (R-one-s*W*R)
    base = resonance_system(width)
    sy, L = with_left_multiplier(base, 1, R)
    # J and H have zero empty value. B_0=PPQ, and
    # B_n (1-a)= B_(n-1) + PP (W^n - W^(n-1)), n>=1.
    # Strip PP and substitute RQ for the candidate generating series.
    col = [v*(one-a-s*one) for v in L]
    col[1] -= one-a
    rhs = -(s*(W-one)*R)
    assert letter_test(sy, [(rhs, col)])
    # Removing the W^n contribution changes the guard without changing B_0.
    assert not letter_test(sy, [(rhs+s*W*R, col)])
    # T=bPP, so D_b(TQ-TQa-T) = PP[Q(1-a)-1]. After removing PP,
    # compare this forcing with D Q a(1-a)-a, obtained from Q=1+D Q a.
    # The letter system for Q uses a chain of b residuals. Build D Q
    # separately by left multiplication and keep the order of the factors.
    D = -(W*(one-W).inv())
    sy, DQ = with_left_multiplier(base, 1, D)
    forcing = [-v*a*(one-a) for v in DQ]
    forcing[1] += one-a
    assert letter_test(sy, [(a-one, forcing)])
    # Omitting -TQa adds Qa after stripping the same prefix.
    missing_cut = forcing[:]
    missing_cut[1] += a
    assert not letter_test(sy, [(a-one, missing_cut)])
    return 4


def flat_infinite(width):
    """Triple (PQ-Z)P. Check the extra cut in both coefficient and word tests."""
    sy = resonance_system(width)
    w = family('b', 'a', '')
    C, _ = weighted(sy, w)
    pairs = [(K(1), 0, 1)]
    extra = [K(), K(), K(-1)]+[K()]*(width-1)
    # Full erased prefix stays inside the first two factors.
    assert check_weight(sy, pairs, extra, w, False)
    # All partial prefixes crossing to the last P have initial row l r_(PQ-Z).
    left = row(row(w.l, C[0]), C[1])
    right = row(w.l, C[2])
    assert left == right
    # Empty-value check for every a^n, using ordered matrix multiplication.
    w0 = family('', 'a', '')
    C0, _ = weighted(sy, w0)
    pq = row(row(w0.l, C0[0]), C0[1])
    z = row(w0.l, C0[2])
    assert dot(row(pq, C0[0]), w0.r) == dot(row(z, C0[0]), w0.r)
    # The coefficient at e already detects deleting the double product ZP.
    assert not (dot(row(pq, C0[0]), w0.r) == K())
    return 4


def every_split(w):
    for i in range(len(w)+1):
        for j in range(i, len(w)+1):
            yield w[:i], w[i:j], w[j:]


def conv(f, g):
    @lru_cache(None)
    def out(w):
        return sum(f(v)*g(t) for v, t in cuts(w))
    return out


def wrapped_coefficients(width):
    """Integer test with no reduction and no use of the rational function code."""
    P, Q, Z, _, _, _ = direct(width)
    PP = conv(P, P)
    W = 'b'*width

    def T(w):
        return int(w.startswith('b'))*PP(w[1:])

    @lru_cache(None)
    def H(w):
        h = T(w)
        if w.startswith('a') and w.endswith(W):
            h += H(w[1:-width])
        return h

    TQ = conv(T, Q)
    PZ = conv(P, Z)

    def forcing(w):
        return TQ(w) - (TQ(w[:-1]) if w.endswith('a') else 0) - T(w)

    @lru_cache(None)
    def J(w):
        j = H(w) + forcing(w)
        if w.startswith('a'):
            j += J(w[1:])-H(w[1:])
        if w.endswith('a'):
            j += J(w[:-1])
        return j

    count = 0
    for w in words(9):
        # Keep the full PP prefix here. Compute B_0=PZ from Z's own
        # recursion and check B_0(1-a)=D_b H + D_b(TQ-TQa-T).
        assert PP(w) + forcing('b'+w) == PZ(w) - (PZ(w[:-1]) if w.endswith('a') else 0)
        assert sum(P(x)*Q(y)*P(z) for x, y, z in every_split(w)) == sum(
            Z(x)*P(y) for x, y in cuts(w))
        assert J(w) == sum(H(x)*Q(y) for x, y in cuts(w))
        # Check the exposed inner product after erasing across the wrapper.
        for n in range(3):
            assert J('a'*n+'b'+w) == sum(
                PP(x)*Q(y) for x, tail in cuts(w)
                if tail.startswith(W*n) for y in (tail[width*n:],))
        count += 1
    return count


def gap_projection():
    """P a [a^-1 (1-b)^-1 a^-1] a Q = P (1-b)^-1 Q.

    Substitute a=x_a+z, b=x_b, with one z per gap. A retained a^m in
    the inverse contributes (-1)^m / (z_0 ... z_m). The two outer series
    must cancel the poles using just their two shared boundaries.
    """
    P, Q, _, _, _, _ = direct(1)

    def left(w):
        return int(w.endswith('a'))*P(w[:-1])

    def right(w):
        return int(w.startswith('a'))*Q(w[1:])

    def middle(t):
        for part, u, last in every_split(t):
            if set(part) <= {'a'} and set(u) <= {'b'} and set(last) <= {'a'}:
                exps = [0]*(len(t)+1)
                for i in range(len(part)+1):
                    exps[i] -= 1
                for i in range(len(t)-len(last), len(t)+1):
                    exps[i] -= 1
                yield (-1)**(len(part)+len(last)), exps

    def entry(x, t, y):
        val = 0
        for sign, powers in middle(t):
            if any(powers[1:-1]):
                continue
            if t:
                val += sign*left(x+'a'*(-powers[0]))*right('a'*(-powers[-1])+y)
            else:
                val += sign*sum(left(x+'a'*j)*right('a'*(-powers[0]-j)+y)
                                for j in range(1-powers[0]))
        return val

    n = 0
    for w in words(8):
        got = sum(entry(*v) for v in every_split(w))
        expected = sum(P(x)*Q(y) for x, t, y in every_split(w) if set(t) <= {'b'})
        assert got == expected
        n += 1
    assert entry('', '', '') == 1
    return n


def check_bridge():
    """Independently sum marked positions and the two terms of the product rule."""
    P, Q, Z, _, _, _ = direct(1)
    count = 0
    for x, y, a in product(words(4), words(4), ABC):
        l = sum(P(u)*Q(v+a+y) for u, v in cuts(x))
        r = sum(P(x+a+u)*Q(v) for u, v in cuts(y))
        assert l+r == Z(x+a+y)
        count += 1
    return count


def check_balanced():
    """Acyclic layered weighted machine. Independent DP and direct paths.

    Each step advances a clock, so silent edges of all three signs are safe.
    Colors must match at the return. Include negative and zero-word paths.
    """
    colors = (0, 1)
    limit = 12

    def choices(i):
        yield 0, None, 'a' if i % 3 == 0 else '', -1
        for c in colors:
            yield 1, c, 'b' if (i+c) % 2 else '', 1+c
            yield -1, c, '' if (i+c) % 3 else 'a', (-1)**(i+c)

    def product_sum(f, g, out, factor=1):
        for x, a in f.items():
            for y, b in g.items():
                out[x+y] += a*b*factor

    @lru_cache(None)
    def inside(i, j, peak):
        if i == j:
            return {'': 1} if peak == 0 else {}
        ans = defaultdict(int)
        for sign, c, w, f in choices(i):
            if sign == 0:
                product_sum({w: f}, inside(i+1, j, peak), ans)
            if sign != 1:
                continue
            for k in range(i+1, j):
                for back, g, v, h in choices(k):
                    if back != -1 or c != g:
                        continue
                    for r in range(peak+1):
                        remaining = peak-max(1, r)
                        if remaining < 0:
                            continue
                        temp = defaultdict(int)
                        product_sum({w: f}, inside(i+1, k, r), temp)
                        mid = {x+v: a*h for x, a in temp.items()}
                        product_sum(mid, inside(k+1, j, remaining), ans)
        return {k: v for k, v in ans.items() if v}

    direct_sums = defaultdict(lambda: defaultdict(int))
    reached = set()

    def walk(i, stack, trace, w, factor):
        if not stack:
            turns = sum(a != b for a, b in zip(trace, trace[1:]))
            peaks = sum(a == 1 and b == -1 for a, b in zip(trace, trace[1:]))
            assert turns == max(0, 2*peaks-1)
            reached.add(peaks)
            direct_sums[i, peaks][w] += factor
        if i == limit or len(stack) > limit-i:
            return
        for sign, c, v, f in choices(i):
            if sign == -1 and (not stack or stack[-1] != c):
                continue
            st = stack+(c,) if sign == 1 else stack[:-1] if sign == -1 else stack
            walk(i+1, st, trace+((sign,) if sign else ()), w+v, factor*f)

    walk(0, (), (), '', 1)
    assert reached == set(range(1+limit//2))
    for i, peak in product(range(limit+1), range(1+limit//2)):
        assert inside(0, i, peak) == {w: v for w, v in direct_sums[i, peak].items() if v}
    return len(reached)*(limit+1)


def check_drain():
    """Delete stays before counting turns. Count insertion positions exactly."""
    n = 0
    for size, bound in product(range(13), range(13)):
        multiplicity = sum(comb(length, size) for length in range(size, 13))
        for trace in product((-1, 1), repeat=size):
            h = 0
            changes = 0
            prev = None
            physical = []
            hidden = False
            for sign in trace:
                h += sign
                if h < 0:
                    break
                changes += int(prev is not None and sign != prev)
                prev = sign
                if changes > bound:
                    break
                if changes == bound and bound % 2 == 0:
                    hidden = True
                    assert sign == 1
                if not hidden:
                    physical.append(sign)
            else:
                balanced = physical + [-1]*sum(physical)
                assert sum(balanced) == 0
                assert sum(a != b for a, b in zip(balanced, balanced[1:])) <= max(0, 2*((bound+1)//2)-1)
                n += multiplicity
    # Independent traversal of histories with stays present. Each legal
    # prefix of length at most twelve contributes once for each valid bound.
    def histories(left, height, last, turns):
        total = 13-turns
        if left:
            total += histories(left-1, height, last, turns)
            total += histories(left-1, height+1, 1, turns+(last == -1))
            if height:
                total += histories(left-1, height-1, -1, turns+(last == 1))
        return total

    assert n == histories(12, 0, 0, 0) == 2144299
    return n


def two_wrapped(width):
    """Both inputs contain a genuinely syntactic pair forcing, with new cuts."""
    P, Q, _, _, _, _ = direct(width)
    PP, QQ = conv(P, P), conv(Q, Q)

    def T(w):
        return PP(w[1:]) if w.startswith('b') else 0

    def S(w):
        return QQ(w[:-1]) if w.endswith('b') else 0

    @lru_cache(None)
    def H(w):
        return T(w)+(H(w[1:-width]) if w.startswith('a') and w.endswith('b'*width) else 0)

    @lru_cache(None)
    def G(w):
        v = S(w)
        if w.endswith('a'):
            for i in range(width, len(w), width):
                if not w.startswith('b'*i):
                    break
                v -= G(w[i:-1])
        return v

    HS, TG, TS = conv(H, S), conv(T, G), conv(T, S)

    @lru_cache(None)
    def J(w):
        v = HS(w)+TG(w)-TS(w)
        if w.startswith('a'):
            v += J(w[1:])-HS(w[1:])
        if w.endswith('a'):
            v += J(w[:-1])-TG(w[:-1])
        return v

    HK = conv(H, G)
    n = 0
    differs = False
    for w in words(10):
        assert HK(w) == J(w)
        differs |= J(w) != HS(w)+TG(w)-TS(w)
        n += 1
    assert differs
    return n


def rational_wrappers(width):
    """In the middle algebra check all noncommuting powers by the base relation."""
    W = literal('b'*width)
    D = -(W*(one-W).inv())
    assert not (W*D-W-D)
    assert W*D
    # Resolvent version in F_p(s), evaluated by regular matrix inversion.
    V = (one-s*W).inv()
    assert not (V*D-D-s*V*(W+D))
    return 3


def pole_gap_shift():
    """Multiply the geometric expansion of 1/(u+z) by u+z through degree 7."""
    u = s
    x = u.inv()
    c = -x
    coeffs = [x]
    for _ in range(7):
        x *= c
        coeffs.append(x)
    # Use the stored neighbors, including the independently checked constant.
    assert u*coeffs[0] == 1
    for n in range(1, len(coeffs)):
        assert u*coeffs[n] + coeffs[n-1] == 0
    return len(coeffs)


def palindrome_obstruction():
    """Read off independent rows from the d-suffix probe of S Q."""
    count = 0

    def S(w):
        return int(len(w) % 2 == 0 and w == w[::-1] and set(w) <= {'a', 'b'})

    def Q(w):
        return int(w == 'c'*(len(w)//2)+'d'*(len(w)//2))

    # At suffix d^j, use unread word reverse(v)c^j. For equal lengths
    # the four-letter alphabet forces the unique contributing cut.
    for n in range(6):
        rows = [''.join(x) for x in product(ABC, repeat=n)]
        for u, v, j in product(rows, rows, range(1, 4)):
            test = u+v[::-1]+'c'*j+'d'*j
            value = sum(S(x)*Q(y) for x, y in cuts(test))
            assert value == int(u == v)
            count += 1
    return count


def nested_splits(width):
    """Different recursive presentations at all top cuts up to seven peaks."""
    W = "b"*width
    P, Q = direct(width)[:2]

    @lru_cache(None)
    def t(i, w):
        if i == 1:
            return int(not w)
        if not w.startswith('b'):
            return 0
        return sum(h(i-1, u)*P(v) for u, v in cuts(w[1:]))

    @lru_cache(None)
    def h(i, w):
        out = t(i, w)
        if w.startswith('a') and w.endswith(W):
            out += h(i, w[1:-width])
        return out

    @lru_cache(None)
    def r(i, w):
        if i == 1:
            return int(not w)
        if not w.endswith('b'):
            return 0
        return sum(Q(u)*g(i-1, v) for u, v in cuts(w[:-1]))

    @lru_cache(None)
    def g(i, w):
        out = r(i, w)
        if w.endswith('a'):
            for j in range(width, len(w), width):
                if not w.startswith('b'*j):
                    break
                out -= g(i, w[j:-1])
        return out

    count = 0
    for level in range(2, 8):
        actual, totals = defaultdict(int), defaultdict(int)
        for i in range(1, level):
            j = level-i

            @lru_cache(None)
            def axes(w):
                hs, tg, ts = 0, 0, 0
                for x, y in cuts(w):
                    hs += h(i, x)*r(j, y)
                    tg += t(i, x)*g(j, y)
                    ts += t(i, x)*r(j, y)
                return hs, tg, ts

            @lru_cache(None)
            def independent(w):
                hs, tg, ts = axes(w)
                result = hs+tg-ts
                if w.startswith('a'):
                    result += independent(w[1:])-axes(w[1:])[0]
                if w.endswith('a'):
                    result += independent(w[:-1])-axes(w[:-1])[1]
                return result

            for w in words(10):
                lhs = sum(h(i, x)*g(j, y) for x, y in cuts(w))
                rhs = independent(w)
                assert lhs == rhs
                # Aggregate the paired values as a bookkeeping check only.
                actual[w] += (-1)**i*(2*i+1)*lhs
                totals[w] += (-1)**i*(2*i+1)*rhs
                count += 1
            # The shortest term using BOTH nonempty wrapper axes can
            # exceed the enumeration limit when width=2 and level=7.
            witness = "a"+"b"*(level-2+2*width)+"a"
            hs, tg, ts = axes(witness)
            cross = sum(h(i, x)*g(j, y) for x, y in cuts(witness))
            assert cross == independent(witness) == hs+tg-ts-1
            count += 1
            # A dropped overlap subtraction disagrees on the all-b forcing.
            assert axes("b"*(level-2))[2]
            independent.cache_clear()
            axes.cache_clear()
        assert actual == totals  # Consistency of totals, excluded from count.
    return count


def inverse_paths():
    """Separate gaps in a [a(1-X)a]^-1 a, X=bP+P b, P=1+aPb.

    Each vertex of an inverse path has a pole of order two. The variable
    at a vertex is shared by its two incident pieces, including the ends.
    """
    P = direct(1)[0]

    def X(w):
        return ((P(w[1:]) if w.startswith('b') else 0)
                + (P(w[:-1]) if w.endswith('b') else 0))

    def M(w):
        if len(w) < 2 or not w.startswith('a') or not w.endswith('a'):
            return 0
        mid = w[1:-1]
        return int(not mid)-X(mid)

    @lru_cache(None)
    def star(w):
        if not w:
            return 1
        return sum(X(u)*star(v) for u, v in cuts(w) if u)

    @lru_cache(None)
    def path(w, pending, omitted, has_incoming):
        # The last exterior a may be retained or inserted even in a mutant.
        out = int((w == 'a' and pending == 0) or (not w and pending == 1))
        # Only the branches below this point take another advancing piece.
        # pending is its left degree. The previous piece supplied 2-pending.
        if has_incoming and (2-pending, pending) == omitted:
            return out
        for i in range(1, len(w)+1):
            for last in range(3):
                coeff = -M('a'*pending+w[:i]+'a'*last)
                if coeff:
                    out += coeff*path(w[i:], 2-last, omitted, True)
        return out

    def value(w, omitted=None):
        # Neither initial choice has an incoming inverse piece.
        out = path(w, 1, omitted, False)
        if w.startswith('a'):
            out += path(w[1:], 2, omitted, False)
        return out

    differences = {(2, 0): {}, (1, 1): {}, (0, 2): {}}
    count = 0
    for w in words(9):
        expected = star(w)
        assert value(w) == expected
        for split, changed in differences.items():
            mutated = value(w, split)
            if mutated != expected:
                changed[w] = (expected, mutated)
        count += 1
    assert count == 1023
    assert not differences[2, 0]
    middle, right = differences[1, 1], differences[0, 2]
    assert len(middle) == 134 and next(iter(middle)) == 'bb'
    assert middle['bb'] == (4, 0)
    assert middle['abbbab'] == (1, 0)  # Still distinct modulo two.
    assert len(right) == 44 and next(iter(right)) == 'abb'
    assert right['abb'] == (1, 2)
    assert star('b'*9) == 2**9
    return count


def shifted_suffix():
    """Check the shifted suffix recurrence by enumerating retained letters.

    T_a and T_b do not commute. T_b is an involution, and d=b^-1.
    The finite series J has a three-peak presentation before truncation.
    """
    I = (1, 0, 0, 1)
    Z = (0, 0, 0, 0)
    T = {'a': (1, 1, 0, 1), 'b': (0, 1, 1, 0)}

    def times(A, B):
        a, b, c, d = A
        x, y, z, r = B
        return a*x+b*z, a*y+b*r, c*x+d*z, c*y+d*r

    def add(A, B, t=1):
        return tuple(x+t*y for x, y in zip(A, B))

    assert times(T['a'], T['b']) != times(T['b'], T['a'])

    def inv(v):
        if v != 'b'*len(v):
            return Z
        return add(Z, T['b'] if len(v) % 2 == 0 else I, (-1)**len(v))

    @lru_cache(None)
    def spelling(u, v):
        # Coefficient at v in (T+x I)_u, by all choices of retained letters.
        if not u:
            return Z if v else I
        ans = times(T[u[0]], spelling(u[1:], v))
        if v.startswith(u[0]):
            ans = add(ans, spelling(u[1:], v[1:]))
        return ans

    @lru_cache(None)
    def product_entry(u, v):
        result = Z
        for x, y in cuts(v):
            result = add(result, times(spelling(u, x), inv(y)))
        return result

    P = direct(1)[0]
    PP = conv(P, P)

    @lru_cache(None)
    def pair(w):
        return ((PP(w[1:]) if w.startswith('b') else 0)
                + (pair(w[1:-1]) if w.startswith('a') and w.endswith('b') else 0))

    forcing = conv(pair, P)

    @lru_cache(None)
    def triple(w):
        return ((forcing(w[1:]) if w.startswith('b') else 0)
                + (triple(w[1:-1]) if w.startswith('a') and w.endswith('b') else 0))

    support = defaultdict(list)
    for w in words(8):
        if triple(w):
            for x, u in cuts(w):
                support[x].append((u, triple(w)))

    @lru_cache(None)
    def coeff(v, x):
        out = Z
        for u, weight in support.get(x, ()):
            out = add(out, product_entry(u, v), weight)
        return out

    count, misses = 0, 0
    for x, v in product(words(8), words(4)):
        lhs = coeff(v, x)
        for a in ABC:
            lhs = add(lhs, times(T[a], coeff(v, x+a)), -1)
        rhs = add(Z, inv(v), triple(x))
        if v:
            rhs = add(rhs, coeff(v[1:], x+v[0]))
        assert lhs == rhs
        misses += coeff(v, x) != rhs
        count += 1
    assert misses
    return count


def restart_exact(width):
    """Rational identities for the full pair along (a+b)^n over F_p(s)."""
    b = literal("b")
    W = literal("b"*width)
    q = K(1)
    for _ in range(width+1):
        q *= s
    t = (1-q)*(1-2*q).inv()
    V = (one-s*W).inv()
    C = (s*t)*W*V
    # S=(1-(P-1))^-1 for P=1+aP b^width.  Start at the row 1.
    cut, power = zero, K(1)
    for j in range(1, width+1):
        power *= s
        cut += power*literal("b"*(width-j))
    L = one+(s*t*(1-q).inv())*cut*V
    assert t == C.e+L.e
    assert not (C-s*W*C-(s*t)*W)
    assert not (L-one-s*(L.D("a")+L.D("b")+C.D("a")+C.D("b")))
    # Mutations dropping either the restart or the erasure into the column.
    assert C-s*W*C
    assert L-one-s*(L.D("a")+L.D("b"))
    # Scalar normalization of t, excluded from the five tests above.
    assert not (t*(1-2*q)-(1-q))
    return 5


def cancel_constraints(mod):
    """Cancel restart terms and check all continuations up to the horizon.

    For the P=1+aPb example store C and L as coefficient tuples in b.
    Use the genuine polynomial block Q=a+b, including arbitrary many cuts.
    """
    horizon = 5
    depth = 3*horizon+4
    row0 = (1,)+(0,)*(depth+horizon+1)
    init = ((0,)*len(row0), row0)

    def plus(U, V, factor=1):
        return tuple((x+factor*y) % mod for x, y in zip(U, V))

    def step(pair, a):
        c, l = pair
        t = (c[0]+l[0]) % mod
        if a == 'a':
            return (0, (c[0]+t) % mod)+c[1:-1], (0,)*len(c)
        return (0,)*len(c), plus(c[1:], l[1:])+(0,)

    def follow(m, w):
        for a in w:
            m = step(m, a)
        return m

    def combine(m, n, factor=1):
        return plus(m[0], n[0], factor), plus(m[1], n[1], factor)

    seq = [init]
    for _ in range(depth):
        m = seq[-1]
        seq.append(combine(step(m, 'a'), step(m, 'b')))

    @lru_cache(None)
    def star(w):
        if not w:
            return 1
        return sum(star(w[2*j:]) for j in range(1, len(w)//2+1)
                   if w.startswith('a'*j+'b'*j)) % mod

    for w in words(9):
        c, l = follow(init, w)
        assert (c[0]+l[0]) % mod == star(w)

    def observations(m):
        return tuple(sum(z[0] for z in follow(m, w)) % mod
                     for w in words(horizon))

    pivots = {}
    clean = None
    for candidate in seq:
        line = observations(candidate)
        for j in sorted(pivots):
            other, m = pivots[j]
            factor = -line[j]
            line = plus(line, other, factor)
            candidate = combine(candidate, m, factor)
        if any(line):
            j = next(j for j, t in enumerate(line) if t)
            inv = pow(line[j], -1, mod)
            pivots[j] = tuple(x*inv % mod for x in line), tuple(
                tuple(x*inv % mod for x in r) for r in candidate)
        elif any(candidate[0]):
            clean = candidate
    assert clean is not None and not any(observations(clean))
    for w in words(horizon):
        actual = follow(clean, w)[0]
        expected = clean[0]
        for a in w:
            expected = ((0,)+expected[:-1] if a == 'a' else (0,)*len(expected))
        assert actual == expected
    counts = len(pivots), len(list(words(horizon)))
    assert counts == (6, 63)
    return counts


def restart_certificate():
    """Full symbolic (C,L) certificate with an actual recurring unmarked cut.

    T=(1,Y,F), Y=Q-1, F=P-Z+Q-1+(P-1)Y+(P-1)F.
    h=(P,Q,Z) as given by the three linear coordinates for width one.
    Each entry below lists L followed by the three entries of C.
    """
    x, A, B = resonance_system(1)
    o = [zero]*4
    X = [-one, one, zero, zero]
    Y = [-one, zero, one, zero]
    R = [[o, o, o], [Y, o, o], [[-one, one, one, -one], X, X]]
    start = [o, o, [one, zero, zero, zero]]

    def add(*args):
        return [[sum(entries, zero) for entries in zip(*cols)]
                for cols in zip(*args)]

    def scale(u, matrix):
        return [[u*y for y in col] for col in matrix]

    def empty(c):
        return c[0].e+dot(x, [v.e for v in c[1:]])

    def diff(c, a):
        L, co = c[0], c[1:]
        lower = L.D(a)
        for i, v in enumerate(co):
            lower += x[i]*v.D(a)+B[a][i]*v
        return [lower]+[sum((z*v for z, v in zip(r, co)), zero) for r in A[a]]

    jumps = {a: [[diff(c, a) for c in r] for r in R] for a in ABC}

    def update(m, a, restart=True):
        result = [diff(c, a) for c in m]
        if restart:
            for col, jump in zip(m, jumps[a]):
                if empty(col):
                    result = add(result, scale(empty(col), jump))
        return result

    def same(m, n):
        return all(not (y-z) for v, w in zip(m, n) for y, z in zip(v, w))

    b = literal('b')
    U = (one-literal('a')-s*one).inv()
    V = (one-s*b).inv()
    m0 = update(start, 'a')
    tail = [zero, b*V, zero, zero]
    f = [[zero, V*(b-(b-one)*U), zero, -U], tail, tail]
    g = update(f, 'b')
    null = [o]*3
    assert same(update(start, 'b'), null)
    assert same(f, add(m0, scale(s, update(f, 'a'))))
    assert same(update(g, 'a'), m0)
    assert same(update(g, 'b'), scale(s, g))
    for m in (start, f, g):
        assert not empty(m[0])
    assert empty(g[2]) == K(1)
    assert not same(update(g, 'a', False), m0)
    assert not same(update(g, 'b', False), scale(s, g))
    return 10


def main():
    if not __debug__:
        raise RuntimeError("The checks require assertions. Run without -O or -OO.")
    print("PASS shifted suffix recurrences", shifted_suffix(), "inverse-path words", inverse_paths())
    print("PASS top split comparisons through seven peaks", sum(nested_splits(i) for i in (1, 2)))
    print("PASS integer pair word/width cases", direct_checks())
    print("PASS right residual and product cases", suffix_checks(), "bridges", check_bridge())
    print("PASS gap projection", gap_projection(), "palindrome probe", palindrome_obstruction())
    print("PASS integer triple and nested word/width cases", sum(wrapped_coefficients(i) for i in (1, 2)))
    print("PASS two wrapped factors", sum(two_wrapped(i) for i in (1, 2)))
    print("PASS balanced path tables", check_balanced(), "drained traces", check_drain())
    for prime in (2, 5, 101):
        setup(prime)
        print("PASS mod", prime, "restart tests", sum(restart_exact(i) for i in (1, 2)),
              "reset rank and clean continuations", cancel_constraints(prime),
              "full restart certificate", restart_certificate())
        print("PASS mod", p, "affine", affine_coefficients(),
              "probe words (c=2)", polynomial_probe(2),
              "probe words (c=1)", polynomial_probe(1),
              "cyclic", cyclic_checks(), "matrix units", matrix_unit_checks(),
              "pair", check_infinite(), "coupled", coupled_certificate(),
              "triple", sum(flat_infinite(i) for i in (1, 2)),
              "wrapped letter tests including negative controls", sum(wrapped_infinite(i) for i in (1, 2)),
              "middle", sum(rational_wrappers(i) for i in (1, 2)),
              "center coefficients", pole_gap_shift())


if __name__ == "__main__":
    main()

