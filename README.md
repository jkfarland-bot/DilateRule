# DilateRule

Lean 4 / Mathlib formalization accompanying J. S. Farland, *Mixed moments of dilated incomplete Gauss sums: the dilate
rule, coincidence sums, and a 2-adic constraint* (preprint, Zenodo, 2026,
[doi:10.5281/zenodo.24805336](https://doi.org/10.5281/zenodo.24805336)).

Software DOI (all versions): [10.5281/zenodo.24802705](https://doi.org/10.5281/zenodo.24802705); v1.0.0:
[10.5281/zenodo.24802706](https://doi.org/10.5281/zenodo.24802706).

For an odd prime `p` let `ψ(x) = e(x/p)` on `ZMod p`, `S(a) = ∑_{n=1}^{(p-1)/2} (-1)^n ψ(2⁻¹ a n²)` (for odd `h` this is the
incomplete Gauss sum `∑ e(h n²/2p)`), `y(a) = Im S(a)/√p`, and `ρ` the Legendre symbol. The paper proves the **dilate
rule**: for even `k` and odd `j_1, …, j_k`, `E_a ∏ y(j_i a) = c(j) (p/q(j)) + O(p^{-1/4+ε})`, with `q(j)` the squarefree
kernel of `∏ j_i` and `c(j)` a sum over the odd solutions of `∑ s_i b_i²/j_i = 0`. This repository formalizes its finite
layer.

## What is formalized

- `sign_form`, `S_eq_gauss`: `e(h n²/2p) = (-1)^n ψ(2⁻¹ h n²)` for odd `h`, so `S(h)` is the incomplete Gauss sum.
- `S_neg`, `y_neg`, `odd_moment`: `S(-a) = conj S(a)`, `y(-a) = -y(a)`, and every odd moment of dilates vanishes.
- `fourier_coeff`: `∑_a S(a) χ⁻¹(a) = χ⁻¹(2) τ(χ⁻¹) H(χ²)`, with `H(η) = ∑_{n ≤ (p-1)/2} (-1)^n η(n)`.
- `kernel`, `odd_orth`: `∑_{a ≠ 0} ψ(a⁻¹ Z) = p [Z = 0] - 1`, and orthogonality of the odd characters.
- `dual_kernel`, `dual_form`: the exact truncated dual form: for `a ≢ 0 (mod p)`, a finite set `B` of natural numbers
  with `b ≢ 0 (mod p)` for every `b ∈ B`, and any weights `w`,
  `∑_{χ odd} χ(8) τ(χρ) (∑_b w(b) χ⁻¹(b)²) χ(a) = ((p-1)/2) ρ(2a) ∑_b w(b) (ψ(X_b) - ρ(-1) ψ(-X_b))`, `X_b = b²(8a)⁻¹`.
- `dilate_mechanism`: for even `k` and any residues `j_i`, `b_i`, `s_i` modulo `p`,
  `∑_{a ≠ 0} ∏_i ρ(2 j_i a) ψ(s_i b_i² (8 j_i a)⁻¹) = ρ(∏ j_i) (p [∑ s_i b_i² j_i⁻¹ = 0] - 1)`. When every `j_i` is
  nonzero modulo `p`, the dilations enter through the factor `ρ(∏ j_i)` and through the coincidence test
  `∑ s_i b_i² j_i⁻¹ ≡ 0 (mod p)`, which decides the value. When some `j_i` is zero modulo `p`, both sides are `0` (every
  summand and the factor `ρ(∏ j_i)` vanish, Lean taking `0⁻¹ = 0`), so the identity says nothing about the coincidence
  test.
- `two_adic`: if `∑ s_i b_i²/j_i = 0` in `ℚ` with `b_i`, `j_i` odd integers and `s_i = ±1`, then `∑ s_i j_i ≡ 0 (mod 8)`
  and `k - 2c + 2n ≡ 0 (mod 4)`, where `c` is the number of `i` with `j_i ≡ 3 (mod 4)` and `n` the number with
  `s_i = -1`.
- `small_coincidence`: for integers `s_i`, `b_i`, `j_i` with every `j_i` nonzero modulo `p` and
  `|∑ s_i b_i² ∏_{l≠i} j_l| < p`, `∑ s_i b_i² j_i⁻¹ ≡ 0 (mod p)` holds exactly when `∑ s_i b_i²/j_i = 0` in `ℚ`. The
  condition `p ∤ j_i` is needed: with one term, `j_1 = p` and `s_1 = b_1 = 1`, the bound holds but the modular sum is
  `0` while the rational sum is `1/p`.
- `coinc_eq_zero`: the vanishing criterion. Let `j = (j_1, ..., j_k)` have positive length and odd entries, and
  suppose that every sign vector `t ∈ {-1, 1}^k` with `∑ t_i j_i ≡ 0 (mod 8)` has all signs equal. Then
  `coinc j s Y = 0` for every sign vector `s ∈ {-1, 1}^k` and every truncation `Y`. Without the sign condition this
  fails: for `j = (1, 1)`, `s = (1, -1)` and `Y = 1`, the tuple `(1, 1)` contributes `1`.
- `coinc_one_one_one`: `coinc (1, 1, 1, q) s Y = 0` for every sign vector `s ∈ {-1, 1}⁴` and every truncation `Y`,
  when `q ≡ 5 (mod 8)`.
- `coinc_two_nonsquare`: `coinc (1, j) s Y = 0` for every sign vector `s ∈ {-1, 1}²` and every truncation `Y`, when
  `j` is not a square.
- `coinc_two_square`: for `j = m²` with `m ≥ 1` and natural numbers `b₁`, `b₂`, the coincidence equation
  `b₁² - b₂²/m² = 0` holds exactly when `b₂ = m b₁`.
- `hasSum_odd_inv_sq`: `∑_{b odd} 1/b² = π²/8`.
- `second_order`: the evaluation of the odd-index series `(2/π²) ∑_{b odd} χ₄(b) χ₄(mb)/(m b²) = χ₄(m)/(4m)` for odd
  `m`.

The limiting conclusions are proved in the companion note, not in Lean: that `c(1, 1, 1, q) = 0` as a limit, that the
square-dilate coincidence sum equals the series of `second_order`, and that `lim E y₁ y_{m²} = χ₄(m)/(4m)`.

`Challenge.lean` restates the definitions and the statements; `Solution.lean` imports the proofs in `DilateRule/`.
Lean's comparator checks the statements against the proofs, which are replayed in the Lean, nanoda and con-ron kernels
(`scripts/verify-comparator.sh`). No `sorry`, no `native_decide`; standard axioms only.

Not formalized: the evaluation of quarter sums through `L(1, ·)` and the Hasse-Davenport relation (which identify the
dual form with `y`), the tail bound, the absolute convergence of the coincidence sums, the uniform bound of Fiedler,
Jurkat and Körner, the local-solubility form of the vanishing criterion, and the assembly of the limit theorem from these
pieces. These are proved in the paper; the scripts in [`numerics/`](numerics/) check them numerically.

## Build

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # needs bubblewrap
```

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

## AI assistance

The Lean code and the numerical scripts were drafted and repaired by Claude (Anthropic), an AI model, and compiled with
lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland,
chose the questions, directed the work, and is responsible for the contents.

## License

Apache-2.0.
