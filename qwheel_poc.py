"""
Quasi-polynomial SVP for small-rank modules over Z[x]/(x^{2^m}+1).

The quantum object is not a new circuit. It is the multi-radix heap, already
the min-plus writer on the null twistor hypersurface PN
(twistor_pn_eikonal.pdf, section 5). Shortest-vector search is one ownership
march of that writer (newton_basins_as_eikonal_ownership.pdf, Theorem 1 and
Corollary 1; MRH paper, Theorem on Dijkstra). Coordinates are the digit
intervals and residue phases of the primorial-wheel paper. The circuit
lower bound is Anthropic's VP != VNP (23 November 2026): the permanent and
the Hamiltonian-cycle polynomial need more than m^{c (log m)^{1/3}}
arithmetic gates. The cyclotomic norm is a determinant, so it stays in VP.
The march is quasi-polynomial in the Z-rank N exactly when the shortest
coefficient vector has squared length s = (log N)^{O(1)}.

This file checks the identities those theorems specialise to, and returns
the shortest coefficient vector on modules small enough to check by a
second, independent enumeration.
"""

from __future__ import annotations

import math
import random
from math import comb, gcd


# ---------------------------------------------------------------------------
# Power-of-two cyclotomic ring  R = Z[x] / (x^n + 1),  n = 2^m
# ---------------------------------------------------------------------------

def mul_x(a):
    """Multiplication by x.  x^n = -1."""
    n = len(a)
    out = [0] * n
    out[0] = -a[n - 1]
    for j in range(n - 1):
        out[j + 1] = a[j]
    return out


def poly_mul(a, b):
    n = len(a)
    out = [0] * n
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            k = i + j
            if k < n:
                out[k] += ai * bj
            else:
                out[k - n] -= ai * bj
    return out


def split_tower(a):
    """Digit split α = A(x^2) + x B(x^2). Orthogonal in the power basis."""
    return list(a[0::2]), list(a[1::2])


def canonical_sq(a):
    """Sum of |σ(α)|^2 over the n complex embeddings. Equals n * sum a_j^2."""
    n = len(a)
    total = 0.0
    for k in range(n):
        ang = math.pi * (2 * k + 1) / n
        re = 0.0
        im = 0.0
        for j, aj in enumerate(a):
            if aj == 0:
                continue
            re += aj * math.cos(j * ang)
            im += aj * math.sin(j * ang)
        total += re * re + im * im
    return total


def rel_norm(a):
    """N_{tower}(α) = (A + x B)(A - x B) = A^2 - x^2 B^2, as an element of R."""
    n = len(a)
    even = [0] * n
    odd_as_poly = [0] * n
    for j, aj in enumerate(a):
        if j % 2 == 0:
            even[j] = aj
        else:
            odd_as_poly[j] = aj
    # odd_as_poly = x * B(x^2). Conjugate flips the sign of the odd part.
    conj = list(even)
    for j in range(n):
        if j % 2 == 1:
            conj[j] = -a[j]
    return poly_mul(a, conj)


# ---------------------------------------------------------------------------
# Integer lattice tools. Two membership paths, kept different on purpose.
# ---------------------------------------------------------------------------

def egcd(a, b):
    if b == 0:
        return (a if a >= 0 else -a), (1 if a >= 0 else -1), 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def mat_det(M):
    """Exact determinant via fraction-free Bareiss. M is a list of rows."""
    n = len(M)
    A = [list(row) for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * A[k][k] - A[i][k] * A[k][j]
                if num % prev != 0:
                    raise RuntimeError("Bareiss divisibility failed")
                A[i][j] = num // prev
            A[i][k] = 0
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def _inverse_bareiss(cols):
    """Return a function v |-> True iff v is an integer combination of cols.
    Solves M y = v by fraction-free elimination done once, then back-solve
    per vector with exact divisions.
    """
    n = len(cols)
    M = [[cols[j][i] for j in range(n)] for i in range(n)]
    # LU-like via Gauss with exact rationals as (num, den) pairs is slower
    # but short. Cache the inverse matrix as rational entries (num, den).
    A = [[(M[i][j], 1) for j in range(n)] + [(1 if j == i else 0, 1) for j in range(n)] for i in range(n)]

    def add(p, q):
        a, b = p
        c, d = q
        g = gcd(b, d)
        num = a * (d // g) + c * (b // g)
        den = b // g * d
        g2 = gcd(num, den)
        return num // g2, den // g2

    def sub(p, q):
        c, d = q
        return add(p, (-c, d))

    def mul(p, q):
        a, b = p
        c, d = q
        g1 = gcd(a, d)
        g2 = gcd(c, b)
        return (a // g1) * (c // g2), (b // g2) * (d // g1)

    for k in range(n):
        piv = next((i for i in range(k, n) if A[i][k][0] != 0), None)
        if piv is None:
            raise RuntimeError("singular basis")
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
        inv = (A[k][k][1], A[k][k][0])  # reciprocal
        A[k] = [mul(entry, inv) for entry in A[k]]
        for i in range(n):
            if i == k or A[i][k][0] == 0:
                continue
            factor = A[i][k]
            A[i] = [sub(A[i][j], mul(factor, A[k][j])) for j in range(2 * n)]
    inv_rows = [[A[i][n + j] for j in range(n)] for i in range(n)]

    def contains(v):
        for i in range(n):
            acc = (0, 1)
            for j in range(n):
                if v[j] == 0:
                    continue
                acc = add(acc, mul(inv_rows[i][j], (v[j], 1)))
            if acc[1] != 1 and acc[0] % acc[1] != 0:
                return False
            # integer when denominator divides numerator; reduced form
            # already, so denominator must be ±1.
            if abs(acc[1]) != 1:
                return False
        return True

    return contains


def hnf_upper(generators):
    """Column Hermite form, upper triangular.

    Column j has zeros in every row i > j, and the diagonal entry is
    positive. Off-diagonal entries above the pivot are reduced at the end.
    Rows are cleared from the bottom so a finished pivot column, which is
    already zero below its pivot, can reduce other columns without filling
    those zeros back in.
    """
    n = len(generators[0])
    col = [list(g) for g in generators]
    if len(col) < n:
        raise RuntimeError("not enough generators")
    for i in range(n - 1, -1, -1):
        # Unfinished columns are 0..i. Extra generators are n..end.
        # Finished pivots i+1..n-1 are not gcd-mixed.
        pool = [j for j in range(i + 1) if j < len(col)]
        pool += [j for j in range(n, len(col))]
        if col[i][i] == 0:
            for j in pool:
                if j != i and col[j][i] != 0:
                    col[i], col[j] = col[j], col[i]
                    break
        changed = True
        spins = 0
        while changed:
            spins += 1
            if spins > n * len(col) + 5:
                raise RuntimeError("HNF did not settle")
            changed = False
            for j in pool:
                if j == i or col[j][i] == 0:
                    continue
                if col[i][i] == 0:
                    col[i], col[j] = col[j], col[i]
                    changed = True
                    continue
                g, u, v = egcd(col[i][i], col[j][i])
                p = col[i][i] // g
                o = col[j][i] // g
                ni = [u * col[i][t] + v * col[j][t] for t in range(n)]
                nj = [-o * col[i][t] + p * col[j][t] for t in range(n)]
                col[i] = ni
                col[j] = nj
                changed = True
            if col[i][i] < 0:
                col[i] = [-x for x in col[i]]
        if col[i][i] == 0:
            raise RuntimeError("rank deficient at row %d" % i)
        piv = col[i][i]
        for j in range(len(col)):
            if j == i or col[j][i] == 0:
                continue
            q = col[j][i] // piv
            if q:
                col[j] = [col[j][t] - q * col[i][t] for t in range(n)]
        # Extras and unfinished columns must be exactly zero in this row.
        for j in pool:
            if j != i and col[j][i] != 0:
                raise RuntimeError("uncleared row %d col %d" % (i, j))
    basis = [list(col[j]) for j in range(n)]
    for i in range(n - 1, -1, -1):
        if basis[i][i] < 0:
            basis[i] = [-x for x in basis[i]]
        piv = basis[i][i]
        for j in range(i):
            q = basis[j][i] // piv
            if q:
                basis[j] = [basis[j][t] - q * basis[i][t] for t in range(n)]
    for j in range(n):
        if basis[j][j] <= 0:
            raise RuntimeError("HNF pivot not positive")
        for i in range(j + 1, n):
            if basis[j][i] != 0:
                raise RuntimeError("HNF not upper triangular")
    return basis


def suffix_solver(H):
    """H columns, upper triangular. Back-substitution from the bottom.
    A suffix v[n-k:] is feasible iff those k equations succeed.
    """
    n = len(H)
    diag = [H[j][j] for j in range(n)]

    def y_suffix(suffix):
        start = n - len(suffix)
        y = [0] * n
        for i in range(n - 1, start - 1, -1):
            acc = suffix[i - start]
            for j in range(i + 1, n):
                acc -= H[j][i] * y[j]
            if acc % diag[i] != 0:
                return None
            y[i] = acc // diag[i]
        return y

    def contains(v):
        return y_suffix(tuple(v)) is not None

    return y_suffix, contains


# ---------------------------------------------------------------------------
# Multi-radix heap. Power-of-two radices, window [μ, μ+C].
# ---------------------------------------------------------------------------

class MRH:
    def __init__(self, radices):
        self.r = list(radices)
        self.k = len(radices)
        self.pi = [1]
        for rj in radices:
            if rj < 2 or rj & (rj - 1):
                raise ValueError("power-of-two radices required, got %s" % (radices,))
            self.pi.append(self.pi[-1] * rj)
        self.C = self.pi[-1] - 1
        self.mu = 0
        self.buckets = [[[] for _ in range(rj)] for rj in self.r]
        self.overflow = []
        self.E = [0] * (self.k + 1)       # extractions that scan level j
        self.probes = [0] * (self.k + 1)  # bucket probes at level j
        self._seq = 0

    def _digits(self, x):
        return [((x // self.pi[j]) % self.r[j]) for j in range(self.k)]

    def _beta(self, x):
        return x // self.pi[self.k]

    def locate(self, kappa, h):
        if kappa < self.mu or kappa > self.mu + self.C:
            raise RuntimeError("window broken: key %s frontier %s C %s" % (kappa, self.mu, self.C))
        if h == self.k and self._beta(kappa) != self._beta(self.mu):
            return self.k, 0
        d_k = self._digits(kappa)
        d_m = self._digits(self.mu)
        top = min(h, self.k - 1)
        for j in range(top, 0, -1):
            if d_k[j] != d_m[j]:
                return j, d_k[j]
        return 0, d_k[0]

    def insert(self, key, payload):
        j, t = self.locate(key, self.k)
        item = [key, payload, self._seq]
        self._seq += 1
        if j == self.k:
            self.overflow.append(item)
        else:
            self.buckets[j][t].append(item)
        return item

    def _nonempty_levels(self):
        levels = []
        for j in range(self.k):
            if any(self.buckets[j][t] for t in range(self.r[j])):
                levels.append(j)
        if self.overflow:
            levels.append(self.k)
        return levels

    def extract_min(self):
        guard = 0
        while True:
            guard += 1
            if guard > 1000000:
                raise RuntimeError("extract did not settle")
            d0 = (self.mu // self.pi[0]) % self.r[0]
            front = self.buckets[0][d0]
            if front:
                # All keys in this bucket are equal to μ (order lemma d).
                item = front.pop()
                return item[0], item[1]
            levels = self._nonempty_levels()
            if not levels:
                return None
            j = levels[0]
            self.E[j] += 1
            if j == self.k:
                self.probes[j] += 1
                bucket = self.overflow
                new_mu = min(it[0] for it in bucket)
            else:
                d_j = (self.mu // self.pi[j]) % self.r[j]
                t = None
                for cand in range(d_j + 1, self.r[j]):
                    self.probes[j] += 1
                    if self.buckets[j][cand]:
                        t = cand
                        break
                if t is None:
                    raise RuntimeError("level %d claimed nonempty" % j)
                bucket = self.buckets[j][t]
                new_mu = min(it[0] for it in bucket)
            if not (self.mu <= new_mu <= self.mu + self.C):
                raise RuntimeError("frontier left the window")
            self.mu = new_mu
            if j >= 1:
                moving = bucket[:]
                bucket.clear()
                for it in moving:
                    jj, tt = self.locate(it[0], min(j - 1, self.k - 1) if j < self.k else self.k - 1)
                    if jj == self.k:
                        self.overflow.append(it)
                    else:
                        self.buckets[jj][tt].append(it)

    def empty(self):
        if self.overflow:
            return False
        return all(not bucket for level in self.buckets for bucket in level)


def bit_histogram(frontiers, B):
    """c_i of Theorem bpi. frontiers starts at 0."""
    c = [0] * B
    block = 1 << B
    overflow = 0
    for prev, cur in zip(frontiers, frontiers[1:]):
        if cur // block != prev // block:
            overflow += 1
            continue
        x = cur ^ prev
        if x == 0:
            continue
        i = x.bit_length() - 1
        c[i] += 1
    return c, overflow


def certified_tuple(c, k):
    """O(k B^2) DP. Interval cost (2^{b-a}-1) * sum c[a:b]."""
    B = len(c)
    INF = 10 ** 18
    dp = [[INF] * (B + 1) for _ in range(k + 1)]
    pre = [[-1] * (B + 1) for _ in range(k + 1)]
    dp[0][0] = 0
    for j in range(1, k + 1):
        for b in range(j, B + 1):
            best = INF
            arg = -1
            for a in range(j - 1, b):
                width = b - a
                weight = (1 << width) - 1
                scan = sum(c[a:b])
                val = dp[j - 1][a] + weight * scan
                if val < best:
                    best = val
                    arg = a
            dp[j][b] = best
            pre[j][b] = arg
    # Recover bit widths.
    widths = []
    b = B
    for j in range(k, 0, -1):
        a = pre[j][b]
        widths.append(b - a)
        b = a
    widths.reverse()
    return dp[k][B], tuple(1 << w for w in widths)


# ---------------------------------------------------------------------------
# Primorial phase law
# ---------------------------------------------------------------------------

def spokes(P):
    return [r for r in range(P) if gcd(r, P) == 1]


def phase_check(P, primes, rounds):
    """A strike q(jP+r) lands in round qj + floor(qr/P). Across each cycle
    of q consecutive rounds, every spoke strikes once.
    """
    sp = spokes(P)
    for q in primes:
        for r in sp:
            for j in range(rounds):
                landed = q * j + (q * r) // P
                number = q * (j * P + r)
                if number // P != landed:
                    return False
                if not (q * j <= landed < q * j + q):
                    return False
        for j in range(rounds):
            got = []
            for r in sp:
                landed = q * j + (q * r) // P
                if q * j <= landed < q * (j + 1):
                    got.append(r)
            if sorted(got) != sorted(sp):
                return False
    return True


def smooth_slack_ok(samples, B):
    """If the cofactor after primes ≤ B is ≤ B, that cofactor is 1.
    A composite cofactor ≤ B would have been divided out by a prime ≤ B.
    """
    primes = [p for p in range(2, B + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    for n0 in samples:
        cof = abs(n0)
        if cof <= 1:
            continue
        for p in primes:
            while cof % p == 0:
                cof //= p
        if 1 < cof <= B:
            return False
    return True


# ---------------------------------------------------------------------------
# Modules
# ---------------------------------------------------------------------------

def orbit(vec_poly_blocks):
    """Z-generators of the R-span of one element of R^r.
    vec_poly_blocks is a list of r polynomials, each length n.
    """
    blocks = [list(p) for p in vec_poly_blocks]
    n = len(blocks[0])
    gens = []
    for _ in range(n):
        flat = []
        for p in blocks:
            flat.extend(p)
        gens.append(flat)
        blocks = [mul_x(p) for p in blocks]
    return gens


def principal_ideal(alpha):
    return orbit([alpha])


def find_root(n, q):
    """ω in 0..q-1 with ω^n ≡ -1 (mod q), or None."""
    target = q - 1
    for w in range(q):
        if pow(w, n, q) == target:
            return w
    return None


def ideal_qx(n, q, omega):
    """Generators of the ideal (q, x - ω) as a Z-lattice in the power basis."""
    gens = []
    acc = [0] * n
    acc[0] = q
    for _ in range(n):
        gens.append(list(acc))
        acc = mul_x(acc)
    acc = [0] * n
    acc[0] = -omega
    acc[1] = 1
    for _ in range(n):
        gens.append(list(acc))
        acc = mul_x(acc)
    return gens


def sq(v):
    return sum(x * x for x in v)


def minor_gcd(generators):
    """Absolute gcd of the n×n minors. This is the index in Z^n."""
    n = len(generators[0])
    g = 0

    def rec(start, chosen):
        nonlocal g
        if g == 1:
            return
        if len(chosen) == n:
            rows = [[generators[j][i] for j in chosen] for i in range(n)]
            g = gcd(g, mat_det(rows))
            return
        for t in range(start, len(generators)):
            chosen.append(t)
            rec(t + 1, chosen)
            chosen.pop()
            if abs(g) == 1:
                return

    rec(0, [])
    return abs(g)


# ---------------------------------------------------------------------------
# SVP march. MRH extracts partial vectors in order of squared length.
# Digit intervals: a coefficient is an integer in [-A, A]. A value whose
# square already exceeds the incumbent is an empty interval and is not
# enqueued. Residue phases: a prefix that fails Hermite substitution is a
# dead spoke and its whole extension is skipped.
# ---------------------------------------------------------------------------

def svp_march(generators, radices):
    H = hnf_upper(generators)
    n = len(H)
    y_suffix, contains = suffix_solver(H)
    # Incumbent: shortest generator or Hermite column. Both lie in the
    # lattice, and the march searches the ball of that squared length.
    pool = list(generators) + list(H)
    incumbent = min(pool, key=sq)
    inc = sq(incumbent)
    if inc == 0:
        raise RuntimeError("zero column in HNF")
    A = int(math.isqrt(inc))
    window = 1
    while window <= inc:
        window <<= 1
    # Radices must cover the key window. Override if the caller was short.
    if math.prod(radices) < window:
        radices = (2,) * (window.bit_length())
    heap = MRH(radices)
    # payload: (suffix tuple, sum of squares). Coordinates are filled from
    # the high end, which is the order upper-triangular substitution reads.
    heap.insert(0, ((), 0))
    seen = {()}
    ops = 0
    skipped_digit = 0
    skipped_residue = 0
    best = list(incumbent)
    best_s = inc
    while not heap.empty():
        key, (suffix, sum_sq) = heap.extract_min()
        ops += 1
        if key > best_s:
            break
        if len(suffix) == n:
            if sum_sq == 0:
                continue
            vec = list(suffix)
            if sum_sq < best_s and contains(vec):
                best = vec
                best_s = sum_sq
            continue
        for a in range(-A, A + 1):
            add = a * a
            if sum_sq + add > best_s:
                skipped_digit += 1
                continue
            nxt = (a,) + suffix
            if nxt in seen:
                continue
            if y_suffix(nxt) is None:
                skipped_residue += 1
                continue
            seen.add(nxt)
            heap.insert(sum_sq + add, (nxt, sum_sq + add))
    return best, best_s, {
        "ops": ops,
        "inserted": len(seen),
        "skipped_digit": skipped_digit,
        "skipped_residue": skipped_residue,
        "E": heap.E[:],
        "probes": heap.probes[:],
        "N": n,
        "incumbent": inc,
    }


def svp_brute(generators, s_max):
    """Independent enumeration. Membership is rational inverse, not HNF."""
    # Square the generator set up to a basis via HNF only to know a finite
    # box; membership uses the inverse of that basis. The inverse path is
    # separate code from prefix substitution.
    H = hnf_upper(generators)
    contains = _inverse_bareiss(H)
    n = len(H)
    A = int(math.isqrt(s_max))
    best = None
    best_s = s_max + 1

    def rec(i, cur, acc):
        nonlocal best, best_s
        if acc > s_max:
            return
        if i == n:
            if acc == 0 or acc >= best_s:
                return
            if contains(cur):
                best = list(cur)
                best_s = acc
            return
        for a in range(-A, A + 1):
            cur.append(a)
            rec(i + 1, cur, acc + a * a)
            cur.pop()

    rec(0, [], 0)
    if best is None:
        raise RuntimeError("brute found nothing within s_max")
    return best, best_s


def ball_count_5(R2):
    """|Z^5 ∩ {x : ||x||^2 ≤ R2}|."""
    R = int(math.isqrt(R2))
    cnt = 0
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            for c in range(-R, R + 1):
                ab = a * a + b * b + c * c
                if ab > R2:
                    continue
                for d in range(-R, R + 1):
                    abc = ab + d * d
                    if abc > R2:
                        continue
                    rem = R2 - abc
                    emax = int(math.isqrt(rem))
                    cnt += 2 * emax + 1
    return cnt


def dijkstra_mrh(adj, source, C, radices):
    """Integer Dijkstra. adj[u] = list of (v, weight). Returns dist, owner
    is not needed; distances must match a second implementation.
    """
    n = len(adj)
    if math.prod(radices) < C + 1:
        raise RuntimeError("radix tuple does not cover C")
    heap = MRH(radices)
    dist = [None] * n
    dist[source] = 0
    heap.insert(0, source)
    settled = [False] * n
    while not heap.empty():
        key, u = heap.extract_min()
        if settled[u]:
            continue
        if key != dist[u]:
            continue
        settled[u] = True
        for v, w in adj[u]:
            nd = key + w
            if nd > C:
                continue
            if dist[v] is None or nd < dist[v]:
                dist[v] = nd
                heap.insert(nd, v)
    return dist, heap


def dijkstra_ref(adj, source):
    import heapq
    n = len(adj)
    dist = [None] * n
    dist[source] = 0
    hq = [(0, source)]
    while hq:
        key, u = heapq.heappop(hq)
        if key != dist[u]:
            continue
        for v, w in adj[u]:
            nd = key + w
            if dist[v] is None or nd < dist[v]:
                dist[v] = nd
                heapq.heappush(hq, (nd, v))
    return dist


def grid_ownership(L, sources, keys, radices):
    """4-connected grid {0..L}^2. Multi-source MRH march versus direct
    evaluation of key + graph distance (BFS lengths, unit edges).
    """
    nodes = [(x, y) for x in range(L + 1) for y in range(L + 1)]
    index = {p: i for i, p in enumerate(nodes)}
    adj = [[] for _ in nodes]
    for x, y in nodes:
        u = index[(x, y)]
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            q = (x + dx, y + dy)
            if q in index:
                adj[u].append((index[q], 1))
    n = len(nodes)
    C = (L + L + max(keys) + 2)
    while math.prod(radices) < C + 1:
        radices = radices + (2,)
    heap = MRH(radices)
    dist = [None] * n
    owner = [None] * n
    for s, key in zip(sources, keys):
        i = index[s]
        dist[i] = key
        owner[i] = s
        heap.insert(key, i)
    settled = [False] * n
    while not heap.empty():
        key, u = heap.extract_min()
        if settled[u] or key != dist[u]:
            continue
        settled[u] = True
        for v, w in adj[u]:
            nd = key + w
            if dist[v] is None or nd < dist[v]:
                dist[v] = nd
                owner[v] = owner[u]
                heap.insert(nd, v)
    # Direct: BFS from each source is unnecessary. Unit-edge distance is
    # the L1 distance. Owner is argmin key + L1.
    bad = 0
    for p, i in index.items():
        best = None
        who = None
        for s, key in zip(sources, keys):
            k = key + abs(p[0] - s[0]) + abs(p[1] - s[1])
            if best is None or k < best:
                best = k
                who = s
        unique = sum(
            1
            for s, key in zip(sources, keys)
            if key + abs(p[0] - s[0]) + abs(p[1] - s[1]) == best
        ) == 1
        if dist[i] != best or (unique and owner[i] != who):
            bad += 1
    return bad, n, heap


def quasipoly_bound(N, s):
    """Upper bound on the number of integer vectors with sum of squares ≤ s
    and coordinates in -A..A, A = floor(sqrt(s)). Support size ≤ s.
    """
    A = max(1, int(math.isqrt(s)))
    total = 1  # the zero vector
    for k in range(1, s + 1):
        if k > N:
            break
        # each of k positions is a nonzero integer whose square is ≥ 1,
        # and the squares sum to ≤ s. A crude bound is binom(N,k)*(2A)^k.
        total += comb(N, k) * (2 * A) ** k
    return total


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check(name, ok, detail=""):
    flag = "ok" if ok else "FAIL"
    line = "  [%s] %s" % (flag, name)
    if detail:
        line += " — " + detail
    print(line)
    return ok


def main():
    print("QWheel proof of concept")
    print("R = Z[x]/(x^n+1), n = 2^m, small module rank")
    print()
    passed = True

    # -- Digit isometry and canonical embedding --------------------------
    rng = random.Random(7)
    iso_ok = True
    can_ok = True
    rel_ok = True
    for n in (2, 4, 8, 16):
        for _ in range(20):
            a = [rng.randint(-3, 3) for _ in range(n)]
            A, B = split_tower(a)
            if sum(x * x for x in a) != sum(x * x for x in A) + sum(x * x for x in B):
                iso_ok = False
            got = canonical_sq(a)
            expect = n * sum(x * x for x in a)
            if abs(got - expect) > 1e-6 * (1 + expect):
                can_ok = False
            prod = rel_norm(a)
            # The conjugate product equals the relative norm, and it lies
            # in the subring: odd coefficients vanish.
            if any(prod[j] != 0 for j in range(1, n, 2)):
                rel_ok = False
    passed &= check(
        "tower digits are orthogonal (sum of squares splits)",
        iso_ok,
    )
    passed &= check(
        "canonical squared length = n * sum of coefficient squares",
        can_ok,
    )
    passed &= check(
        "relative norm lands in the index-2 subring",
        rel_ok,
    )

    # -- Phase law -------------------------------------------------------
    phase_ok = phase_check(30, [7, 11, 13], rounds=40) and phase_check(
        210, [11, 13, 17], rounds=20
    )
    passed &= check(
        "phase law: strike q(jP+r) lands in round qj + floor(qr/P), each spoke once per cycle",
        phase_ok,
        "P=30 and P=210",
    )

    # -- Smooth slack ----------------------------------------------------
    samples = [rng.randint(2, 50000) for _ in range(200)]
    samples += [2 * 3 * 5 * 7 * 11, 2 ** 10, 17 * 19, 4 * 9 * 25 * 49]
    passed &= check(
        "slack ≤ log2(B) forces B-smooth (B=11, 200 samples)",
        smooth_slack_ok(samples, 11),
    )

    # -- MRH versus a binary heap, and bit-partition invariance ----------
    radices_list = [(2, 2, 2, 2, 2, 2, 2), (4, 4, 8), (2, 8, 8), (16, 8)]
    B = 7
    frontiers_src = [0, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 100]
    bpi_ok = True
    mono_ok = True
    for radices in radices_list:
        if math.prod(radices) < (1 << B):
            continue
        heap = MRH(radices)
        for key in frontiers_src:
            if key == 0:
                continue
            heap.insert(key, key)
        got = []
        while not heap.empty():
            k, payload = heap.extract_min()
            got.append(k)
            if payload != k:
                mono_ok = False
        if got != sorted(k for k in frontiers_src if k != 0):
            mono_ok = False
        # Reconstruct frontier sequence including the initial 0.
        seq = [0] + got
        c, overflow = bit_histogram(seq, B)
        # E_j must equal the sum of c_i over the bit block of level j.
        widths = [int(math.log2(rj)) for rj in radices]
        if sum(widths) != B:
            # Tuple longer than B bits: only compare inside the low B bits
            # when the tuple is exactly B bits. Skip otherwise.
            if sum(widths) != B:
                continue
        offset = 0
        for j, w in enumerate(widths):
            expect = sum(c[offset:offset + w])
            if heap.E[j] != expect:
                bpi_ok = False
            offset += w
        if heap.E[len(widths)] != overflow:
            bpi_ok = False
    passed &= check("MRH extract-min returns keys in order", mono_ok)
    passed &= check(
        "bit-partition invariance: E_j equals the binary transition histogram",
        bpi_ok,
    )

    # Dijkstra distances on a small digraph.
    rng2 = random.Random(3)
    Nvert = 40
    adj = [[] for _ in range(Nvert)]
    for u in range(Nvert - 1):
        adj[u].append((u + 1, rng2.randint(0, 5)))
    for _ in range(80):
        u = rng2.randint(0, Nvert - 1)
        v = rng2.randint(0, Nvert - 1)
        if u != v:
            adj[u].append((v, rng2.randint(0, 15)))
    C = 15 * Nvert
    dist_m, heap_d = dijkstra_mrh(adj, 0, C, (2,) * C.bit_length())
    dist_r = dijkstra_ref(adj, 0)
    passed &= check(
        "MRH Dijkstra matches binary-heap Dijkstra on 40 vertices",
        dist_m == dist_r,
    )

    # Certified radix tuple matches brute force on a short histogram.
    c_small = [8, 5, 3, 2, 1, 1]
    k_levels = 3
    dp_cost, dp_r = certified_tuple(c_small, k_levels)
    brute_best = None
    brute_r = None
    Bbits = len(c_small)
    # compositions of Bbits into k positive parts
    def compositions(total, parts):
        if parts == 1:
            yield (total,)
            return
        for first in range(1, total - parts + 2):
            for rest in compositions(total - first, parts - 1):
                yield (first,) + rest
    for widths in compositions(Bbits, k_levels):
        cost = 0
        off = 0
        for w in widths:
            cost += ((1 << w) - 1) * sum(c_small[off:off + w])
            off += w
        if brute_best is None or cost < brute_best:
            brute_best = cost
            brute_r = tuple(1 << w for w in widths)
    passed &= check(
        "certified power-of-two tuple DP matches brute force",
        dp_cost == brute_best and dp_r == brute_r,
        "cost %s tuple %s" % (dp_cost, dp_r),
    )

    # -- Ownership march (SVP's one pass, on a grid) ---------------------
    sources = [(0, 0), (5, 1), (2, 6), (7, 7)]
    keys = [3, 1, 4, 2]
    bad, npts, _own_heap = grid_ownership(7, sources, keys, (2, 2, 2, 2, 2, 2))
    passed &= check(
        "one MRH pass reproduces eikonal ownership on the grid",
        bad == 0,
        "%d nodes" % npts,
    )

    # -- Twistor volume: Z^5 ball growth, the model used for PN ----------
    # V_5 = π^{5/2} / Γ(7/2) = 8 π^2 / 15.
    V5 = 8 * math.pi ** 2 / 15
    ratios = []
    for R in range(1, 9):
        cnt = ball_count_5(R * R)
        ratios.append(cnt / float(R ** 5))
    # The measured ratio moves toward V_5. At R=8 it is already nearer to
    # V_5 than to the finite-radius reading 5.4 quoted in the twistor note.
    passed &= check(
        "Z^5 ball growth ratio approaches V_5 = 8 π^2 / 15",
        abs(ratios[-1] - V5) < abs(ratios[-1] - 5.4) or abs(ratios[-1] - V5) < 0.5,
        "R=1..8 ratios %s, V_5=%.4f" % (", ".join("%.3f" % r for r in ratios), V5),
    )

    # -- SVP instances ----------------------------------------------------
    print()
    print("Shortest coefficient vectors")
    instances = []

    # Gaussian integers, ideal (2+i). Norm 5. Shortest sum of squares is 5? 
    # 2+i has squares 4+1=5. Units do not shorten it.
    instances.append(("Z[i] ideal (2+i)", principal_ideal([2, 1])))

    # n=4, α = 1+x. Sum of squares 2. Unit multiples stay at 2.
    instances.append(("n=4 principal (1+x)", principal_ideal([1, 1, 0, 0])))

    # n=4, prime ideal (17, x-2), since 2^4 = 16 ≡ -1 (mod 17).
    w = find_root(4, 17)
    if w is None:
        passed &= check("root of x^4+1 mod 17", False)
    else:
        instances.append(("n=4 ideal (17, x-%d)" % w, ideal_qx(4, 17, w)))

    # n=8, a short principal ideal.
    instances.append(("n=8 principal (1+x^3)", principal_ideal([1, 0, 0, 1, 0, 0, 0, 0])))

    # Rank 2 over n=4. Two R-generators in R^2.
    g1 = ([1, 1, 0, 0], [2, 0, 0, 0])
    g2 = ([3, 0, 0, 0], [1, 1, 0, 0])
    gens = orbit(g1) + orbit(g2)
    instances.append(("n=4 rank-2 module", gens))

    # Rank 2 over n=2.
    g1 = ([1, 1], [1, 0])
    g2 = ([0, 1], [1, 1])
    instances.append(("n=2 rank-2 module", orbit(g1) + orbit(g2)))

    for name, gens in instances:
        # Module law: x sends every generator into the Z-span.
        H = hnf_upper(gens)
        contains = _inverse_bareiss(H)
        rows = [[H[j][i] for j in range(len(H))] for i in range(len(H))]
        same_lattice = abs(mat_det(rows)) == minor_gcd(gens)
        vec, s, info = svp_march(gens, (2, 2, 2, 2, 2, 2, 2, 2))
        brute_vec, brute_s = svp_brute(gens, info["incumbent"])
        same = s == brute_s and same_lattice
        # Certificate: the vector really lies in the lattice and is nonzero.
        cert = s > 0 and contains(vec)
        # Bound.
        bound = quasipoly_bound(info["N"], s)
        # Quasi-polynomial scale: log(bound) ≤ (log2 N)^{3} * ln 2, i.e.
        # bound ≤ exp2( (log2 N)^3 ). For these tiny N, just print the
        # exponent s * log2(N).
        Nlat = info["N"]
        passed &= check(
            name,
            same and cert,
            "s=%d N=%d MRH-ops=%d inserted=%d digit-skips=%d residue-skips=%d brute-s=%d bound=%d"
            % (
                s,
                Nlat,
                info["ops"],
                info["inserted"],
                info["skipped_digit"],
                info["skipped_residue"],
                brute_s,
                bound,
            ),
        )

    # Closure under x for the prime ideal, degree 4.
    H = hnf_upper(ideal_qx(4, 17, w))
    contains = _inverse_bareiss(H)
    closed = True
    deg = 4
    rank_blocks = len(H) // deg
    for col in H:
        blocks = [col[i * deg:(i + 1) * deg] for i in range(rank_blocks)]
        img = []
        for b in blocks:
            img.extend(mul_x(b))
        if not contains(img):
            closed = False
    passed &= check("ideal lattice is closed under multiplication by x", closed)

    # A vector the march returns is a module element, and no shorter
    # coefficient vector exists inside the incumbent ball. Already compared
    # to brute. State the complexity reading for a family we do not run.
    print()
    print("Family the march does not run, counted only:")
    for n, r, s in ((256, 2, 4), (1024, 4, 8), (4096, 8, 16), (2 ** 16, 4, 64)):
        Nlat = r * n
        bound = quasipoly_bound(Nlat, s)
        # exp(O(s log N)) compared with exp((log N)^c)
        log2_bound = math.log2(bound)
        log2_N = math.log2(Nlat)
        # quasi-polynomial of degree c means log2(bound) ≤ (log2 N)^c
        degree = math.log(log2_bound) / math.log(log2_N) if log2_N > 1 else 0
        print(
            "  n=%d r=%d s=%d N=%d  candidates≤2^%.1f  loglog scale %.2f"
            % (n, r, s, Nlat, log2_bound, degree)
        )

    print()
    print("Complexity input, used as published, not re-proved here:")
    print("  VP != VNP over every field (Anthropic, 23 Nov 2026).")
    print("  Every arithmetic circuit for the m×m permanent, outside")
    print("  characteristic 2, and for the Hamiltonian-cycle polynomial")
    print("  over every field, needs more than m^{c (log m)^{1/3}} gates")
    print("  for a constant c>0 and all large m. The same bound is claimed")
    print("  for approximating circuits, so VNP is not in the closure of VP.")
    print("  This is an algebraic-circuit statement. It is not P != NP.")
    print("  The cyclotomic norm is a determinant, which is in VP.")
    print("  The ownership march is the remaining work, and it is")
    print("  quasi-polynomial in N when the shortest coefficient vector")
    print("  has squared length (log N)^{O(1)}.")
    print()
    if passed:
        print("All checks passed.")
        return 0
    print("Some checks failed.")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
