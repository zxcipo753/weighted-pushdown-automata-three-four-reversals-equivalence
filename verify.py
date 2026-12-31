"""Finite algebraic sanity checks for the examples in Section 11.

The tests use the standard library and exact arithmetic over the integers
and F_p(s). They check particular word families on a binary alphabet.
They do not implement the certificate search or certify the general proof.
"""
from functools import lru_cache
from itertools import product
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
    """Section 2. Tests are (regular constant, regular column)."""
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
    """Equations (13)-(14), with a common final state column.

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
    The linear recursion for Z is independent of the cut sum defining PQ.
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
    # A full Section 8 certificate on the concrete comparisons.
    # f_n = D_(a^n) F.  D_a f_n = f_(n+1) by syntax.
    # D_b f_n = 0 and f_n(e)=0 are checked over F_p(s).
    # The forward block ba gives input words (ab)^n. Check the orientation
    # on the weight itself, since F vanishes on either family.
    ab = family("", "ba", "")
    assert ab.D("a").D("b").e == s
    assert ab.D("b").D("a").e == 0
    tests = 2
    for width in (1, 2):
        sy = resonance_system(width)
        pairs = [(K(1), 0, 1)]
        extra = [K(), K(), K(-1)]+[K()]*(width-1)
        assert not (family("", "a", "")*literal("a")-family("", "a", "", 1))
        assert check_weight(sy, pairs, extra, family("", "a", ""), True)
        assert check_weight(sy, pairs, extra, family("b", "a", ""), False)
        # Force a nonempty discrepancy, invisible on the all-a axis.
        bad = extra[:]
        bad[1] += K(1)
        bad[0] -= K(1)
        assert check_weight(sy, pairs, bad, family("", "a", ""), True)
        assert not check_weight(sy, pairs, bad, family("b", "a", ""), False)
        assert check_weight(sy, pairs, extra, ab, True)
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
        assert not (w*literal("a")-family("", "a", end, 1))
        assert check_weight(sy, pairs, extra, family("b", "a", end, 1), False)
    assert not (literal("b")-literal("")*literal("b"))
    assert check_weight(sy, pairs, extra, literal("bb"), False)
    # Dropping the second cut term breaks the initial derivative at bb.
    assert not check_weight(sy, pairs[:1], extra, literal("bb"), False)
    return 9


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
    """Check (5), transposition, (6) and the erased-word summation (13)."""
    P, Q, Z, _, _, _ = direct(2)

    def E(v, w):
        return sum(P(x)*Q(y+v[::-1]) for x, y in cuts(w))

    def T(w, t):
        return sum(P(x)*Q(y+t) for x, y in cuts(w))

    n = 0
    for w, v in product(words(4), words(3)):
        assert E(v, w) == T(w, v[::-1])
        for a in ABC:
            assert E(v+a, w) == E(v, w+a)-P(w+a)*Q(v[::-1])
            assert T(w, a+v) == T(w+a, v)-P(w+a)*Q(v)
        left = sum(P(v+x)*Q(y) for x, y in cuts(w))
        left += sum(P(t)*Q(u+w) for t, u in cuts(v) if u)
        assert left == Z(v+w)
        n += 1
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


def main():
    print("PASS direct cut and recursion comparisons", direct_checks())
    print("PASS suffix, transpose and product checks", suffix_checks())
    for prime in (2, 5, 101):
        setup(prime)
        # Run symbolic positive and negative tests, over the full F_p(s).
        print("PASS mod", p, "affine", affine_coefficients(),
              "probe words (c=2)", polynomial_probe(2),
              "probe words (c=1)", polynomial_probe(1),
              "cyclic", cyclic_checks(), "matrix units", matrix_unit_checks(),
              "symbolic", check_infinite(), "coupled", coupled_certificate())


if __name__ == "__main__":
    main()
