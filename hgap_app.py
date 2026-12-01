"""Application of the compiled readout certificate, with the torus sphere.

The march, the rows, and the residue test follow March.lean, MLWE.lean, and
HGap.lean. The sphere is ballCount. On a closed 1-cochain the march dimension
is closedDof = n*m+1, and the edge count 2*n*m is the larger sphere.
"""

import math


def sq_sum(v):
    return sum(x * x for x in v)


def dot(a, b):
    n = min(len(a), len(b))
    return sum(a[i] * b[i] for i in range(n))


class Row:
    def __init__(self, diag, lower):
        self.diag = diag
        self.lower = list(lower)


def solve(rows, v):
    if len(rows) != len(v):
        return None
    if not rows:
        return []
    tail = solve(rows[1:], v[1:])
    if tail is None:
        return None
    diag = rows[0].diag
    if diag == 0:
        return None
    num = v[0] - dot(rows[0].lower, tail)
    if num % diag != 0:
        return None
    return [num // diag] + tail


def ball_count(n, s):
    if n == 0:
        return 1
    return _ball_go_count(n - 1, s, math.isqrt(s))


def _ball_go_count(n, s, fuel):
    key = (n, s, fuel)
    hit = _COUNT.get(key)
    if hit is not None:
        return hit
    if fuel == 0:
        total = ball_count(n, s)
    else:
        total = _ball_go_count(n, s, fuel - 1)
        if fuel * fuel <= s:
            total += 2 * ball_count(n, s - fuel * fuel)
    _COUNT[key] = total
    return total


_COUNT = {}
_VECS = {}


def ball_vecs(n, s):
    key = (n, s)
    hit = _VECS.get(key)
    if hit is not None:
        return hit
    if n == 0:
        out = [[]]
    else:
        fuel_max = math.isqrt(s)
        layer = [[0] + xs for xs in ball_vecs(n - 1, s)]
        for fuel in range(1, fuel_max + 1):
            if fuel * fuel <= s:
                sub = ball_vecs(n - 1, s - fuel * fuel)
                layer = (
                    layer
                    + [[fuel] + xs for xs in sub]
                    + [[-fuel] + xs for xs in sub]
                )
        out = layer
    _VECS[key] = out
    return out


def march_slot(rows, s, k, ball):
    if k == 0:
        return None
    for v in ball:
        if sq_sum(v) == k and solve(rows, v) is not None:
            return v
    return None


def first_some(rows, s):
    ball = ball_vecs(len(rows), s)
    for k in range(0, s + 1):
        v = march_slot(rows, s, k, ball)
        if v is not None and sq_sum(v) > 0:
            return v
    return None


def error_block(q, B, t):
    if not B or not t:
        return []
    b, restB = B[0], B[1:]
    tv, restt = t[0], t[1:]
    lower = [0] * len(restB) + list(b) + [-tv]
    return [Row(q, lower)] + error_block(q, restB, restt)


def secret_block(s):
    if not s:
        return []
    xs = s[1:]
    return [Row(1, [0] * (len(xs) + 1))] + secret_block(xs)


def hom_row(M):
    return Row(M, [])


def mlwe_rows(M, q, B, t, s):
    return error_block(q, B, t) + secret_block(s) + [hom_row(M)]


def q_rows(q, B, s):
    t = [0] * len(B)
    return error_block(q, B, t) + secret_block(s)


def mlwe_vec(M, e, s):
    return [-x for x in e] + list(s) + [M]


def cres(q, a):
    r = a % q
    return min(abs(r), abs(q - r))


def res_norm(q, B, z):
    total = 0
    for b in B:
        c = cres(q, dot(b, z))
        total += c * c
    return total


def residue_gap(q, B, secret_len, R):
    """ResidueGap: the secret-coordinate sphere, not the edge sphere."""
    if B and not (R < q * q):
        return False, 0
    tested = 0
    for z in ball_vecs(secret_len, R):
        tested += 1
        weight = sq_sum(z)
        if weight == 0 or weight > R:
            continue
        if not (R < weight + res_norm(q, B, z)):
            return False, tested
    return True, tested


def scale_of(e, s):
    sigma = sq_sum(e) + sq_sum(s)
    M = sigma + 1
    R = 4 * sigma + M * M
    S = sigma + M * M
    return sigma, M, R, S


def check(name, ok, detail=""):
    flag = "ok" if ok else "FAIL"
    line = "  [%s] %s" % (flag, name)
    if detail:
        line += " — " + detail
    print(line)
    return ok


def run_readout(q, B, t, s, e):
    sigma, M, R, S = scale_of(e, s)
    cert_rows = q_rows(q, B, s)
    full_rows = mlwe_rows(M, q, B, t, s)
    cert = first_some(cert_rows, R)
    got = first_some(full_rows, S)
    planted = mlwe_vec(M, e, s)
    return {
        "sigma": sigma,
        "M": M,
        "R": R,
        "S": S,
        "cert": cert,
        "got": got,
        "planted": planted,
        "q_dim": len(cert_rows),
        "full_dim": len(full_rows),
        "secret_dim": len(s),
    }


def quasipoly_bound(N, s):
    A = max(1, math.isqrt(s))
    total = 1
    for k in range(1, s + 1):
        if k > N:
            break
        total += math.comb(N, k) * (2 * A) ** k
    return total


def wrap(n, x):
    return x % n


def isum(k, f):
    total = 0
    for i in range(k):
        total += f(i)
    return total


def b_of(m, b_tail, period, x, y):
    if y == 0:
        return period - isum(m - 1, lambda t: b_tail(x, t + 1))
    return b_tail(x, y)


def a_row(n, a0, b, y, x):
    if y == 0:
        return a0(x)
    return a_row(n, a0, b, y - 1, x) + b(wrap(n, x + 1), y - 1) - b(x, y - 1)


def curl(n, m, a, b, x, y):
    return a(x, y) + b(wrap(n, x + 1), y) - a(x, wrap(m, y + 1)) - b(x, y)


def edges_of(n, m, params):
    """Pack closed parameters (a0, b-tail for y>0, one period) and expand."""
    a0_len = n
    tail_len = n * (m - 1)
    if len(params) != a0_len + tail_len + 1:
        raise ValueError("parameter length")
    a0_vals = params[:a0_len]
    tail_vals = params[a0_len : a0_len + tail_len]
    period = params[-1]

    def a0(x):
        return a0_vals[x]

    def b_tail(x, y):
        if y == 0:
            return 0
        return tail_vals[x * (m - 1) + (y - 1)]

    def b(x, y):
        return b_of(m, b_tail, period, x, y)

    def a(x, y):
        return a_row(n, a0, b, y, x)

    faces = [
        curl(n, m, a, b, x, y) for x in range(n) for y in range(m)
    ]
    edge = [a(x, y) for x in range(n) for y in range(m)]
    edge += [b(x, y) for x in range(n) for y in range(m)]
    return edge, faces


def closed_dof(n, m):
    return n * m + 1


def edge_count(n, m):
    return 2 * n * m


def saved_dof(n, m):
    return n * m - 1


def torus_sample(n, m, q, column):
    """Secret is one closed-cochain parameter vector. Rows see every parameter."""
    dim = closed_dof(n, m)
    secret = [0] * dim
    secret[0] = 1
    B = []
    for i in range(dim):
        row = [0] * dim
        row[i] = column
        B.append(row)
    e = [0] * dim
    t = [dot(b, secret) for b in B]
    return B, t, secret, e


def main():
    ok = True
    print("HGap application")

    B11 = [[3]]
    out = run_readout(11, B11, [3], [1], [0])
    gap, tested = residue_gap(11, B11, 1, out["R"])
    ok &= check(
        "inst11 certificate empty",
        out["cert"] is None and gap,
        "R=%d residue-tested=%d" % (out["R"], tested),
    )
    ok &= check(
        "inst11 readout",
        out["got"] == out["planted"] == [0, 1, 2],
        "got %s" % (out["got"],),
    )
    secret_sphere = ball_count(1, out["R"])
    q_sphere = ball_count(out["q_dim"], out["R"])
    ok &= check(
        "inst11 residue sphere",
        tested == secret_sphere and secret_sphere < q_sphere,
        "secret %d < q-ary %d" % (secret_sphere, q_sphere),
    )

    B3 = [[1]]
    out3 = run_readout(3, B3, [1], [1], [0])
    ok &= check(
        "inst3 certificate finds a vector",
        out3["cert"] is not None and sq_sum(out3["cert"]) <= out3["R"],
        "cert %s" % (out3["cert"],),
    )
    ok &= check(
        "inst3 readout",
        out3["got"] == [1, 1, 0] and out3["got"] != out3["planted"],
        "got %s planted %s" % (out3["got"], out3["planted"]),
    )

    print("torus sphere")
    n, m = 2, 2
    q, column = 11, 3
    B, t, secret, e = torus_sample(n, m, q, column)
    edge, faces = edges_of(n, m, secret)
    dof = closed_dof(n, m)
    edges = edge_count(n, m)
    saved = saved_dof(n, m)
    ok &= check(
        "closed parameters",
        len(secret) == dof == n * m + 1 and edges == 2 * n * m and saved == n * m - 1,
        "dof %d edges %d saved %d" % (dof, edges, saved),
    )
    ok &= check(
        "expanded cochain is closed",
        len(edge) == edges and all(c == 0 for c in faces),
        "edge sq %d" % sq_sum(edge),
    )
    out_t = run_readout(q, B, t, secret, e)
    gap_t, tested_t = residue_gap(q, B, dof, out_t["R"])
    closed_sphere = ball_count(dof, out_t["R"])
    edge_sphere = ball_count(edges, out_t["R"])
    ok &= check(
        "torus certificate empty",
        out_t["cert"] is None and gap_t and tested_t == closed_sphere,
        "R=%d tested %d" % (out_t["R"], tested_t),
    )
    ok &= check(
        "torus readout",
        out_t["got"] == out_t["planted"],
        "got %s" % (out_t["got"],),
    )
    ok &= check(
        "torus sphere is the closed ball",
        closed_sphere < edge_sphere and tested_t == closed_sphere,
        "closed %d < edges %d  (bound %d < %d)"
        % (
            closed_sphere,
            edge_sphere,
            quasipoly_bound(dof, out_t["R"]),
            quasipoly_bound(edges, out_t["R"]),
        ),
    )

    print("sphere table  s=2")
    for gn, gm in ((2, 2), (3, 3), (4, 4), (8, 8)):
        d = closed_dof(gn, gm)
        ecount = edge_count(gn, gm)
        cs = ball_count(d, 2)
        es = ball_count(ecount, 2)
        row_ok = cs < es and ecount - d == saved_dof(gn, gm)
        ok &= check(
            "Z/%d x Z/%d" % (gn, gm),
            row_ok,
            "closed %d  edges %d" % (cs, es),
        )

    print("all checks passed" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
