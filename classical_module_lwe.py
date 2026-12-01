"""Sparse Module-LWE readout at fixed rank and fixed k.

D = 2*rank*n + 1 is the number of rows of the embedding. bitLen D = floor(log2 D)+1.
marchTime_quasiPolyTime says that for every fixed k, every D >= 2, and every
squared length s <= bitLen(D)^k,

    marchTime D s <= 2 ^ (bitLen(D) ^ (2*k+6)).

Each printed row is that exponent. It applies when the secret and the error
together have squared length at most bitLen(D)^k, and when the t-free gap holds.
For each fixed rank and each fixed k the exponent grows as (log n)^(2*k+6).

ModuleLWETheorem quantifies over every secret and every error with coefficients
in [-noise, noise], including dense ones. On that family the squared length grows
with n, so k is forced by the length and is not the fixed k of these rows.
"""

RANKS = range(1, 9)
DEGREES = [1 << a for a in range(5, 17)] + [1 << 29]
KS = (1, 2, 3)


def dimension(rank, n):
    return 2 * rank * n + 1


def bit_len(d):
    return d.bit_length()


def classical_exponent(rank, n, k):
    return bit_len(dimension(rank, n)) ** (2 * k + 6)


def length_allowed(rank, n, k):
    return bit_len(dimension(rank, n)) ** k


def formal_exponent(rank, n):
    """rank^8 * (log2 n)^2, the ModuleLWETheorem shape at c = 1."""
    return (rank ** 8) * (n.bit_length() - 1) ** 2


def forced_k(rank, n, noise):
    """Least k with bitLen(D)^k >= S, for S = sigma + (sigma+1)^2 and sigma = 2*rank*n*noise^2."""
    sigma = 2 * rank * n * noise * noise
    S = sigma + (sigma + 1) ** 2
    L = bit_len(dimension(rank, n))
    k = 0
    power = 1
    while power < S:
        k += 1
        power *= L
    return sigma, S, L, k, L ** (2 * k + 6)


def main():
    print("Sparse readout at fixed rank and fixed k.")
    print("Each row requires s <= bitLen(D)^k. The exponent is bitLen(D)^(2k+6).")
    print("Dense secrets force k to grow with n. Those inputs are outside these rows.")
    print()
    header = (
        f"{'rank':>4} {'n':>10} {'k':>2} {'D':>12} {'bitLen':>6} "
        f"{'s<=':>8} {'exponent':>20} {'formal_c1':>16}"
    )
    print(header)
    rows = 0
    previous = {}
    for rank in RANKS:
        for n in DEGREES:
            formal = formal_exponent(rank, n)
            for k in KS:
                D = dimension(rank, n)
                L = bit_len(D)
                exponent = classical_exponent(rank, n, k)
                allowed = length_allowed(rank, n, k)
                key = (rank, k)
                if key in previous and not exponent > previous[key]:
                    raise SystemExit(f"exponent did not grow at rank {rank} n {n} k {k}")
                previous[key] = exponent
                base = n.bit_length() - 1
                if exponent > base ** (2 * k + 6) * (L ** (2 * k + 6)):
                    raise SystemExit("exponent is not a power of the bit length")
                print(
                    f"{rank:4d} {n:10d} {k:2d} {D:12d} {L:6d} "
                    f"{allowed:8d} {exponent:20d} {formal:16d}"
                )
                rows += 1
    print()
    print(f"rows {rows}  ranks 1..8  degrees {len(DEGREES)}  k in {list(KS)}")
    print("On each (rank, k) the sparse exponent strictly increased with n.")
    sigma, S, L, k, cap = forced_k(2, 256, 3)
    print(
        f"Dense box rank 2 n 256 noise 3: sigma {sigma} S {S} L {L} "
        f"least k {k} packaged exponent {cap}."
    )
    print("That k is forced by S. It is not a row of the fixed-k table.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
