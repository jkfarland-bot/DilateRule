module

public import Mathlib

@[expose] public section

/-!
# Definitions

Let `p` be an odd prime, `M = (p-1)/2` and `ψ = ZMod.stdAddChar`, so `ψ(x) = e(x/p)`.

* `S p a = ∑_{n=1}^{M} (-1)^n ψ(2⁻¹ a n²)`. For odd `h`, `S p h` is the incomplete Gauss sum
  `∑_{n=1}^{M} e(h n²/2p)` (`sign_form`, `S_eq_gauss`).
* `y p a = Im S(a)/√p`.
* `H p η = ∑_{n=1}^{M} (-1)^n η(n)` for a character `η`.
* `rho p`: the Legendre symbol as a complex character.
* `oddProj χ = (1 - χ(-1))/2`, which is `1` on odd characters and `0` on even ones.
* `coinc j s Y`: the truncated coincidence sum
  `∑_{b_i odd, b_i ≤ Y} ∏ χ₄(b_i)/b_i · [∑ s_i b_i²/j_i = 0]`.
-/

open Finset

namespace DilateRule

section prime

variable (p : ℕ) [Fact p.Prime]

/-- The additive character `ψ(x) = e(x/p)`. -/
noncomputable abbrev ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar

/-- `S(a) = ∑_{n=1}^{(p-1)/2} (-1)^n ψ(2⁻¹ a n²)`. -/
noncomputable def S (a : ZMod p) : ℂ :=
  ∑ n ∈ Icc 1 ((p - 1) / 2), (-1 : ℂ) ^ n * ψ p ((2 : ZMod p)⁻¹ * a * (n : ZMod p) ^ 2)

/-- `y(a) = Im S(a)/√p`. -/
noncomputable def y (a : ZMod p) : ℝ := (S p a).im / Real.sqrt p

/-- `H(η) = ∑_{n=1}^{(p-1)/2} (-1)^n η(n)`. -/
noncomputable def H (η : MulChar (ZMod p) ℂ) : ℂ := ∑ n ∈ Icc 1 ((p - 1) / 2), (-1 : ℂ) ^ n * η n

/-- The Legendre symbol as a character with values in `ℂ`. -/
noncomputable def rho : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

end prime

/-- `(1 - χ(-1))/2`: `1` for odd `χ`, `0` for even `χ`. -/
noncomputable def oddProj {p : ℕ} (χ : MulChar (ZMod p) ℂ) : ℂ := (1 - χ (-1)) / 2

/-- The truncated coincidence sum of a tuple `j` and a sign vector `s`:
`∑_{b_i odd, b_i ≤ Y} ∏ χ₄(b_i)/b_i · [∑ s_i b_i²/j_i = 0]`. -/
noncomputable def coinc {k : ℕ} (j : Fin k → ℕ) (s : Fin k → ℤ) (Y : ℕ) : ℝ :=
  ∑ b ∈ Fintype.piFinset (fun _ : Fin k => (Icc 1 Y).filter Odd),
    if (∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ)) = 0 then
      ∏ i, ((ZMod.χ₄ (b i : ZMod 4) : ℤ) : ℝ) / (b i : ℝ) else 0

end DilateRule
