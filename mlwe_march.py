"""
Module-LWE search on R = Z[x]/(x^n+1), n a power of two.

The ownership march in qwheel_poc.py finds a short vector by walking the
coefficient ball. For a centered-binomial secret that ball is exponential in
the Z-rank. This file is the next step that the ring actually allows: split
the secret in half, match the public equation in the middle, and check the
error bound. It is verified by recovering planted secrets. The extrapolated
cost on the published ML-KEM and ML-DSA secrets stays exponential in the
degree: the quasipolynomial degree needed to name the same number grows as
the degree grows.
"""

from __future__ import annotations

import math
import random


def center(x, q):
    x %= q
    if x > q // 2:
        x -= q
    return x


def negacyclic_mul(a, b):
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


def matvec(A, s):
    """A is a list of rows, each row a list of polynomials. s is a column of polynomials."""
    n = len(s[0])
    out = []
    for row in A:
        acc = [0] * n
        for poly, secret in zip(row, s):
            prod = negacyclic_mul(poly, secret)
            for i, v in enumerate(prod):
                acc[i] += v
        out.append(acc)
    return out


def error_of(A, s, t, q):
    prod = matvec(A, s)
    return [[center(t[r][i] - prod[r][i], q) for i in range(len(t[r]))] for r in range(len(t))]


def flat_secret(s):
    out = []
    for poly in s:
        out.extend(poly)
    return out


def unflat(values, k, n):
    return [list(values[i * n:(i + 1) * n]) for i in range(k)]


def plant(n, rows, cols, q, eta_s, eta_e, rng):
    A = [
        [[rng.randrange(q) for _ in range(n)] for _ in range(cols)]
        for _ in range(rows)
    ]
    s = [[rng.randint(-eta_s, eta_s) for _ in range(n)] for _ in range(cols)]
    e = [[rng.randint(-eta_e, eta_e) for _ in range(n)] for _ in range(rows)]
    raw = matvec(A, s)
    t = []
    for r in range(rows):
        t.append([center(raw[r][i] + e[r][i], q) for i in range(n)])
    return A, s, e, t


def contrib_table(A, n, cols):
    """Linear image of each secret coefficient.

    contrib[v][r][t] is the integer added to output (r, t) by setting
    secret variable v to 1. Variable v = poly * n + pos.
    """
    rows = len(A)
    table = []
    for poly in range(cols):
        for pos in range(n):
            image = [[0] * n for _ in range(rows)]
            for r in range(rows):
                coeff = A[r][poly]
                for j, aj in enumerate(coeff):
                    if aj == 0:
                        continue
                    k = pos + j
                    if k < n:
                        image[r][k] += aj
                    else:
                        image[r][k - n] -= aj
            table.append(image)
    return table


def apply_vars(table, values, rows, n):
    acc = [[0] * n for _ in range(rows)]
    for v, val in enumerate(values):
        if val == 0:
            continue
        image = table[v]
        for r in range(rows):
            row_acc = acc[r]
            row_im = image[r]
            for t in range(n):
                row_acc[t] += val * row_im[t]
    return acc


def iter_cube(length, eta):
    """Every vector in [-eta, eta]^length, then stop."""
    if length == 0:
        yield []
        return
    value = [-eta] * length
    while True:
        yield value
        p = 0
        while p < length and value[p] == eta:
            value[p] = -eta
            p += 1
        if p == length:
            return
        value[p] += 1


def mitm(A, t, q, eta_s, eta_e, cols, n):
    """Split the secret coefficients in half and match a projection of A s.

    A hit is accepted only when the whole error vector lies in [-eta_e, eta_e].
    Returns (secret or None, left list size, projection width).
    """
    rows = len(A)
    N = cols * n
    half = N // 2
    table = contrib_table(A, n, cols)
    alphabet = range(-eta_s, eta_s + 1)
    err_alphabet = range(-eta_e, eta_e + 1)
    base_s = 2 * eta_s + 1
    base_e = 2 * eta_e + 1
    # Projection width so a random list collides about once.
    lam = 1
    if q > base_e:
        ratio = math.log(base_s) / math.log(q / base_e)
        lam = max(1, int(math.ceil(half * ratio)))
    # Cap the projection for the machines this check runs on. Correctness
    # does not depend on the cap; a short projection only adds candidates
    # that the full error check rejects.
    lam = min(lam, rows * n, 3)
    coords = [(r, i) for r in range(rows) for i in range(n)][:lam]

    def project(acc, extra=None):
        key = []
        for j, (r, i) in enumerate(coords):
            val = acc[r][i]
            if extra is not None:
                val += extra[j]
            key.append(center(val, q))
        return tuple(key)

    left_map = {}
    left_count = 0
    for value in iter_cube(half, eta_s):
        acc = apply_vars(table, list(value) + [0] * (N - half), rows, n)
        for extra in iter_cube(lam, eta_e):
            key = project(acc, extra)
            left_map.setdefault(key, []).append(list(value))
            left_count += 1

    checked = 0
    right_table = [table[half + j] for j in range(N - half)]
    for value in iter_cube(N - half, eta_s):
        acc = apply_vars(right_table, value, rows, n)
        key = []
        for r, i in coords:
            key.append(center(t[r][i] - acc[r][i], q))
        for left in left_map.get(tuple(key), ()):
            checked += 1
            secret = unflat(left + list(value), cols, n)
            err = error_of(A, secret, t, q)
            if all(abs(x) <= eta_e for row in err for x in row):
                return secret, left_count, lam, checked
    return None, left_count, lam, checked


def brute(A, t, q, eta_s, eta_e, cols, n):
    N = cols * n
    value = [-eta_s] * N
    while True:
        secret = unflat(value, cols, n)
        err = error_of(A, secret, t, q)
        if all(abs(x) <= eta_e for row in err for x in row):
            return secret
        p = 0
        while p < N:
            if value[p] < eta_s:
                value[p] += 1
                break
            value[p] = -eta_s
            p += 1
        else:
            return None


def mitm_bits(secret_coeffs, q, eta_s, eta_e):
    """Log2 of the left-list size at the collision-balancing projection width."""
    half = secret_coeffs // 2
    base_s = 2 * eta_s + 1
    base_e = 2 * eta_e + 1
    if q <= base_e:
        lam = secret_coeffs  # degenerate modulus; count the whole cube
    else:
        ratio = math.log(base_s) / math.log(q / base_e)
        lam = max(1, int(math.ceil(half * ratio)))
    return (half * math.log2(base_s)) + (lam * math.log2(base_e)), lam


def brute_bits(secret_coeffs, eta_s):
    return secret_coeffs * math.log2(2 * eta_s + 1)


def needed_degree(bits, N):
    """Smallest c with (log2 N)^c >= bits. Grows with N for an exponential family."""
    logN = math.log2(N)
    if bits <= 1 or logN <= 1:
        return 0.0
    return math.log(bits) / math.log(logN)


def main():
    rng = random.Random(11)
    print("Module-LWE meet-in-the-middle on Z[x]/(x^n+1)")
    print()
    trials = [
        (4, 2, 2, 97, 1, 1),
        (8, 2, 2, 257, 1, 1),
        (4, 1, 1, 97, 1, 1),
        (4, 2, 2, 97, 2, 1),
    ]
    passed = True
    exact = 0
    alternate = 0
    for n, rows, cols, q, eta_s, eta_e in trials:
        ok = True
        for seed in range(3):
            rng.seed(1000 * n + 10 * cols + seed)
            A, s, e, t = plant(n, rows, cols, q, eta_s, eta_e, rng)
            found, left_n, lam, checked = mitm(A, t, q, eta_s, eta_e, cols, n)
            if found is None:
                ok = False
                break
            err = error_of(A, found, t, q)
            if any(abs(x) > eta_e for row in err for x in row):
                ok = False
                break
            if flat_secret(found) == flat_secret(s):
                exact += 1
            else:
                alternate += 1
            if n * cols <= 8:
                brute_s = brute(A, t, q, eta_s, eta_e, cols, n)
                if brute_s is None:
                    ok = False
                    break
        flag = "ok" if ok else "FAIL"
        print(
            "  [%s] n=%d k=(%d,%d) q=%d eta=(%d,%d)  left-list on last trial %d  projection %d"
            % (flag, n, rows, cols, q, eta_s, eta_e, left_n, lam)
        )
        passed = passed and ok

    print()
    print("Published secrets, secret-only search. List size is 2^bits.")
    print("c is the quasipolynomial degree that matches this one size: bits = (log2 N)^c.")
    print("An exponential family forces c to grow.")
    header = "%-12s %6s %5s %5s %8s %8s %8s %6s" % (
        "set", "N", "eta", "q", "brute", "mitm", "lam", "c",
    )
    print(header)
    sets = [
        ("ML-KEM-512", 2, 2, 256, 3, 2, 3329),
        ("ML-KEM-768", 3, 3, 256, 2, 2, 3329),
        ("ML-KEM-1024", 4, 4, 256, 2, 2, 3329),
        ("ML-DSA-44", 4, 4, 256, 2, 2, 8380417),
        ("ML-DSA-65", 6, 5, 256, 4, 4, 8380417),
        ("ML-DSA-87", 8, 7, 256, 2, 2, 8380417),
    ]
    for name, rows, cols, n, eta_s, eta_e, q in sets:
        N = cols * n
        b = brute_bits(N, eta_s)
        m, lam = mitm_bits(N, q, eta_s, eta_e)
        c = needed_degree(m, N)
        print(
            "%-12s %6d %5d %5d %8.0f %8.0f %8d %6.2f"
            % (name, N, eta_s, q, b, m, lam, c)
        )

    print()
    print("Same shape as ML-KEM-512, degree doubled, rank 2, eta 3, q 3329.")
    print("%8s %8s %10s %10s %8s" % ("n", "N", "mitm", "bits/N", "c"))
    for m_deg in range(5, 17):
        n = 1 << m_deg
        N = 2 * n
        m, _lam = mitm_bits(N, 3329, 3, 2)
        c = needed_degree(m, N)
        print("%8d %8d %10.0f %10.3f %8.2f" % (n, N, m, m / N, c))

    print()
    print(
        "Openers: %d planted secrets, %d alternate secrets that meet the same error bound."
        % (exact, alternate)
    )
    if passed and exact + alternate == len(trials) * 3:
        print("Every trial opened.")
        return 0
    print("A trial failed.")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
