# Numerical checks

These scripts check the statements of the paper independently of the Lean development. They are checks over a finite
range, not proofs. Character sums and moments are computed in floating point, with the tolerances stated below;
coincidence conditions and the 2-adic constraint are checked exactly in integers.

- `fl_check.py` (Python 3, standard library). Output: `fl_check_out.txt`. Checks the formalized statements: the sign form,
  the Fourier coefficients, the orthogonality kernel, odd orthogonality and the dual kernel for all arguments at the
  twelve primes `5 ≤ p ≤ 43` (characters built explicitly, tolerance `1e-9` to `1e-6`); the dilate mechanism on random
  arguments (fixed seed) for `k = 2, 4`; the 2-adic constraint on all 124,052 solutions with `k = 4`, odd `j_i ≤ 15`, odd
  `b_i ≤ 31`; the vanishing for `(1, 1, 1, q)`, `q ≡ 5 (mod 8)`, `q ≤ 61`; the coincidences of `(1, j)` for odd `j < 200`
  and the second-order constant by partial sums (tolerance `1e-5`, the bound on the tail).
- `dr1_dual.py` (Python 3). Output: `dr1_out.txt`. The Fourier coefficients (to `1e-13`), the quarter-sum formula and the
  coefficients of `y` (Lemma 2.4, to the accuracy of the partial sums used for `L(1, ·)`), and the truncated dual form with
  `Y = 5` (to `1e-14`), at `p = 13, 29, 31, 43`.
- `dr2_moments.py` (Python 3, numpy). Output: `dr2_out.txt`. Direct moments at the 200 consecutive primes after 200001
  and the regression on `(p/q(j))` (`python3 dr2_moments.py 200001 200`).
- `dr3_coinc.py` (Python 3, numpy). Output: `dr3_out.txt`. Fourth-order coincidence constants with `b_i ≤ B` by
  meet-in-the-middle with exact integer keys; the constants are summed in floating point
  (`python3 dr3_coinc.py 400 800 1600`).
- `dr4_sixth.py` (Python 3, numpy). Output: `dr4_out.txt`. Sixth-order constants, in floating point.
- The moments of `dr2_moments.py` are floating-point averages over the primes listed.

Result: 0 mismatches; the tables of Section 5 of the paper are the outputs of `dr2`, `dr3` and `dr4`.
