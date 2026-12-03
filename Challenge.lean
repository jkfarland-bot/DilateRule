module

public import Mathlib

@[expose] public section

/-!
# The dilate rule for incomplete Gauss sums: the finite layer (statements)

This file is the statement surface for Lean's comparator. It restates the definitions of `DilateRule/Defs.lean` and
states each result with `sorry`; `Solution.lean` proves every statement with the same name and type, using the
development in `DilateRule/`.
-/

open Finset Complex ComplexConjugate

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


/-! ## The sums `S` and `y` -/

theorem sign_form {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h n : ℕ) (hh : h % 2 = 1) :
    cexp (2 * Real.pi * I * (((h * n ^ 2 : ℕ) : ℂ) / (2 * p))) = (-1 : ℂ) ^ n * ψ p ((2 : ZMod p)⁻¹ * h * n ^ 2) := by
  sorry

theorem S_eq_gauss {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h : ℕ) (hh : h % 2 = 1) :
    ∑ n ∈ Icc 1 ((p - 1) / 2), cexp (2 * Real.pi * I * (((h * n ^ 2 : ℕ) : ℂ) / (2 * p))) = S p h := by
  sorry

theorem S_neg {p : ℕ} [hp : Fact p.Prime] (a : ZMod p) : S p (-a) = conj (S p a) := by
  sorry

theorem y_neg {p : ℕ} [hp : Fact p.Prime] (a : ZMod p) : y p (-a) = -y p a := by
  sorry

theorem odd_moment {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : Odd k) (j : Fin k → ZMod p) :
    ∑ a : ZMod p, ∏ i, y p (j i * a) = 0 := by
  sorry

theorem fourier_coeff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (χ : MulChar (ZMod p) ℂ) :
    ∑ a : ZMod p, S p a * χ⁻¹ a = χ⁻¹ 2 * gaussSum χ⁻¹ (ψ p) * H p (χ ^ 2) := by
  sorry

/-! ## Orthogonality and the dual form -/

theorem kernel {p : ℕ} [hp : Fact p.Prime] (Z : ZMod p) :
    ∑ a : ZMod p, (if a = 0 then 0 else ψ p (a⁻¹ * Z)) = if Z = 0 then (p : ℂ) - 1 else -1 := by
  sorry

theorem odd_orth {p : ℕ} [hp : Fact p.Prime] (t : ZMod p) :
    ∑ χ : MulChar (ZMod p) ℂ, oddProj χ * χ t =
      ((p : ℂ) - 1) / 2 * ((if t = 1 then 1 else 0) - (if t = -1 then 1 else 0)) := by
  sorry

theorem dual_kernel {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ χ : MulChar (ZMod p) ℂ, oddProj χ * χ 8 * gaussSum (χ * rho p) (ψ p) * (χ⁻¹ b) ^ 2 * χ a =
      ((p : ℂ) - 1) / 2 * rho p (2 * a) *
        (ψ p (b ^ 2 * (8 * a)⁻¹) - rho p (-1) * ψ p (-(b ^ 2 * (8 * a)⁻¹))) := by
  sorry

theorem dual_form {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) (B : Finset ℕ)
    (hB : ∀ b ∈ B, (b : ZMod p) ≠ 0) (w : ℕ → ℂ) :
    ∑ χ : MulChar (ZMod p) ℂ, oddProj χ * χ 8 * gaussSum (χ * rho p) (ψ p) *
        (∑ b ∈ B, w b * (χ⁻¹ (b : ZMod p)) ^ 2) * χ a =
      ((p : ℂ) - 1) / 2 * rho p (2 * a) * ∑ b ∈ B, w b *
        (ψ p ((b : ZMod p) ^ 2 * (8 * a)⁻¹) - rho p (-1) * ψ p (-((b : ZMod p) ^ 2 * (8 * a)⁻¹))) := by
  sorry

theorem dilate_mechanism {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : Even k) (j b s : Fin k → ZMod p) :
    ∑ a : ZMod p, (if a = 0 then 0 else ∏ i, rho p (2 * j i * a) * ψ p (s i * b i ^ 2 * (8 * j i * a)⁻¹)) =
      rho p (∏ i, j i) * (if ∑ i, s i * b i ^ 2 * (j i)⁻¹ = 0 then (p : ℂ) - 1 else -1) := by
  sorry

/-! ## Coincidences -/

theorem two_adic {k : ℕ} (s b j : Fin k → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hb : ∀ i, Odd (b i))
    (hj : ∀ i, Odd (j i)) (h : ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ) = 0) :
    (∑ i, s i * j i ≡ 0 [ZMOD 8]) ∧
      ((k : ℤ) - 2 * ((univ.filter fun i => j i % 4 = 3).card : ℤ) +
        2 * ((univ.filter fun i => s i = -1).card : ℤ) ≡ 0 [ZMOD 4]) := by
  sorry

theorem small_coincidence {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (s b j : Fin k → ℤ) (hj : ∀ i, (j i : ZMod p) ≠ 0)
    (hsmall : |∑ i, s i * b i ^ 2 * ∏ l ∈ univ.erase i, j l| < p) :
    (∑ i, (s i : ZMod p) * (b i : ZMod p) ^ 2 * (j i : ZMod p)⁻¹ = 0) ↔
      ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ) = 0 := by
  sorry

theorem coinc_eq_zero {k : ℕ} (hk : 0 < k) (j : Fin k → ℕ) (hj : ∀ i, Odd (j i))
    (hmix : ∀ t : Fin k → ℤ, (∀ i, t i = 1 ∨ t i = -1) → (∑ i, t i * j i ≡ 0 [ZMOD 8]) →
      (∀ i, t i = 1) ∨ (∀ i, t i = -1))
    (s : Fin k → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (Y : ℕ) : coinc j s Y = 0 := by
  sorry

theorem coinc_one_one_one (q : ℕ) (hq : q % 8 = 5) (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (Y : ℕ) :
    coinc ![1, 1, 1, q] s Y = 0 := by
  sorry

theorem coinc_two_nonsquare (j : ℕ) (hj : ¬ IsSquare j) (s : Fin 2 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (Y : ℕ) :
    coinc ![1, j] s Y = 0 := by
  sorry

theorem coinc_two_square (m b₁ b₂ : ℕ) (hm : 0 < m) :
    (b₁ : ℚ) ^ 2 / 1 - (b₂ : ℚ) ^ 2 / ((m ^ 2 : ℕ) : ℚ) = 0 ↔ b₂ = m * b₁ := by
  sorry

theorem hasSum_odd_inv_sq :
    HasSum (fun b : ℕ => if Odd b then 1 / (b : ℝ) ^ 2 else 0) (Real.pi ^ 2 / 8) := by
  sorry

theorem second_order (m : ℕ) (hm : Odd m) :
    HasSum (fun b : ℕ => if Odd b then
        2 / Real.pi ^ 2 * (((ZMod.χ₄ (b : ZMod 4) * ZMod.χ₄ ((m * b : ℕ) : ZMod 4) : ℤ) : ℝ) / ((b : ℝ) * (m * b : ℕ)))
        else 0)
      (((ZMod.χ₄ (m : ZMod 4) : ℤ) : ℝ) / (4 * m)) := by
  sorry

end DilateRule
