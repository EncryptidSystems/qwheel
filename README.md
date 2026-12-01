# QWheel: a machine-checked short-vector march

This repository holds one white paper and a Lean 4 formalization, without Mathlib, of a classical march on upper-triangular integer bases, together with a Module-LWE readout under a decidable gap.

The white paper is by Gregory Disney-Leugers, Encryptid Systems, 1 December 2026. The formalization is Lean 4.36.0.

## The paper

| Paper | PDF | Lean |
| --- | --- | --- |
| QWheel: a machine-checked short-vector march for triangular lattices and Module-LWE readouts | [`papers/qwheel_whitepaper.pdf`](papers/qwheel_whitepaper.pdf) | [`March.lean`](March.lean), [`HGap.lean`](HGap.lean) |

The source of the PDF is [`papers/qwheel_whitepaper.tex`](papers/qwheel_whitepaper.tex). A good place to start is [`March.lean`](March.lean), at `latticeSVP` and `marchTime_quasiPolyTime`, and [`HGap.lean`](HGap.lean), at `moduleLWE_readout_scaled_cert`.

## What is formalized

The march lists every integer vector of length `N` and squared length at most `s`, keeps those that pass back-substitution, and returns a shortest positive lattice vector. One step in `marchTime` is one quadratic back-substitution on one short suffix. There is no `sorry`. The printed theorems depend on `propext`, `Classical.choice`, and `Quot.sound`. `hgapCert_false_inst3` depends on `propext` and `Quot.sound`.

| What | Stated in | Checked by |
| --- | --- | --- |
| Shortest vector on an upper-triangular basis, with coverage of the ball | `March.lean` `latticeSVP` | `lake build` |
| Charged cost `2^((⌊log₂ N⌋+1)^(2k+6))` whenever `s ≤ (⌊log₂ N⌋+1)^k` | `March.lean` `marchTime_quasiPolyTime` | `lake build` |
| Module-LWE embedding `(-e, s, M)` and the scaled readout | `MLWE.lean` | `lake build` |
| The gap as an empty march on the `t`-free `q`-ary rows, and as a residue inequality | `HGap.lean` `hgap_iff_march`, `hgap_iff_residue` | `lake build` |
| Readout with that certificate in place of the gap hypothesis | `HGap.lean` `moduleLWE_readout_scaled_cert` | `lake build` |
| `q = 11` returns the planted vector; `q = 3` returns a different one | `HGap.lean` `inst11_readout`, `readout_scaled_needs_hgap` | `lake build`, `hgap_app.py` |
| Closed 1-cochains on `Z/n × Z/m` | `Entropy.lean` `two_periods`, `torus_h1`, `torus_march` | `lake build` |
| Six coefficient lattices, the certificate samples, and the list sizes in the paper | `qwheel_poc.py`, `hgap_app.py`, `mlwe_march.py`, `classical_module_lwe.py` | those programs |

`marchTime_quasiPolyTime` is the cost theorem:

```lean
def bitLen (N : Nat) : Nat := N.log2 + 1

def QuasiPolyTime (c k : Nat) (T : Nat → Nat → Nat) : Prop :=
  ∀ N s, 2 ≤ N → s ≤ bitLen N ^ k → T N s ≤ 2 ^ (bitLen N ^ c)

theorem marchTime_quasiPolyTime (k : Nat) : QuasiPolyTime (2 * k + 6) k marchTime
```

The sparse readout in the paper is this cost theorem together with `moduleLWE_readout_scaled_cert`. Fix the rank and fix `k`. Let `D = 2·rank·n + 1` and `L = ⌊log₂ D⌋ + 1`, and let `σ = ‖e‖² + ‖s‖²` and `S = σ + (σ+1)²`. If `S ≤ L^k` and the march on the `t`-free `q`-ary rows with budget `4σ + (σ+1)²` returns nothing, the march on the full rows returns `(-e, s, σ+1)` or its negative, and `marchTime D S` is at most `2^(L^(2k+6))`. For each fixed rank and each fixed `k` that is quasi-polynomial in `n`. The hypothesis is on `S`: the secret and the error together have polylogarithmically many nonzero coefficients.

[`ModuleLWETheorem`](https://github.com/anthropics/formal-math/blob/main/lattices/PaperDefs/P01/Cases.lean) in the Galactic paper returns the secret for every secret and every error with coefficients in `[-noise, noise]`, with no gap condition, in time `2^(c·rank^8·(log₂ n)^2)`. On that family `σ = 2·rank·n·noise²` grows linearly in `n`, so the least `k` with `L^k ≥ S` grows with `n`. The packaged exponent is then of order `n²` times a polylogarithmic factor. The Galactic paper covers dense secrets with no gap condition. QWheel's quasi-polynomial readout covers sparse secrets under the decidable gap. Neither claims a break of the standardized parameter sets. The white paper records the comparison, including ML-KEM and ML-DSA list sizes.

## Not formalized, or outside the bound

`marchTime` is a defined function. Lean has no cost semantics; the link to the march is the accounting in the definitions, one back-substitution per ball vector per slot. `qwheel_poc.py` runs a multi-radix heap. `digitSkip`, `lengthBreak`, and `residueSkipAll` are proved. The heap itself is not formalized. `hgap_app.py` follows the Lean march.

`Entropy.lean` is the forward-difference complex on `Z/n × Z/m`. It does not contain a Poincaré inequality. The closed-cochain count is not an input to the Module-LWE readout.

The numerical bounds `quasipolyBound 2 5 = 25` and the rest, and the ML-KEM-512 density window, are closed by `native_decide`. The main theorems do not depend on those proofs.

## How to check it

With [elan](https://github.com/leanprover/elan) installed and the toolchain `leanprover/lean4:v4.36.0`:

```
lake build
python qwheel_poc.py
python hgap_app.py
python mlwe_march.py
python classical_module_lwe.py
```

`lake build` completes with no Mathlib download. Each Python program prints its pass line and exits 0. `classical_module_lwe.py` prints 312 rows, one exponent `L^(2k+6)` for each rank from 1 to 8, each degree `2^5` through `2^16` and `2^29`, and `k = 1, 2, 3`, under the hypothesis `s ≤ L^k`.

**What a reader has to trust:** the statements and the definitions in `March.lean`, `MLWE.lean`, `HGap.lean`, and `Entropy.lean`, and, for the tables, the four Python programs. That those statements say what the white paper says is for the reader to judge.

**Security.** The first build downloads the Lean toolchain if it is not already installed. Compiling Lean runs its tactics with the rights of your user. The project has no package dependencies.

## How the files are laid out

| Path | What it holds |
| --- | --- |
| `papers/` | the white paper, PDF and TeX |
| `March.lean` | rows, back-substitution, the ball, `latticeSVP`, `marchTime_quasiPolyTime` |
| `MLWE.lean` | the Module-LWE embedding, the scaled readout, the ML-KEM-512 list density |
| `HGap.lean` | the gap as a certificate, the residue form, the two evaluated instances |
| `Entropy.lean` | closed 1-cochains on `Z/n × Z/m` |
| `qwheel_poc.py` | the heap march, six solved coefficient lattices |
| `hgap_app.py` | the certificate, the readout, the torus balls |
| `mlwe_march.py` | meet-in-the-middle list sizes and twelve planted secrets |
| `classical_module_lwe.py` | the sparse-readout exponents |

## License

MIT. See [LICENSE](LICENSE).
