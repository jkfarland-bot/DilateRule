module

public import DilateRule.Defs

public section

/-! # The sign form, conjugation, odd moments and the Fourier coefficients -/

open Finset Complex ComplexConjugate

namespace DilateRule

variable {p : ℕ} [hp : Fact p.Prime]

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

lemma inv_two_eq (hp2 : p ≠ 2) : (2 : ZMod p)⁻¹ = (((p + 1) / 2 : ℕ) : ZMod p) := by
  have hpo : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
  rw [inv_eq_of_mul_eq_one_right]
  have : 2 * ((p + 1) / 2) = p + 1 := by omega
  have h := congrArg (fun x : ℕ => (x : ZMod p)) this
  push_cast at h; rw [h, ZMod.natCast_self, zero_add]

/-- **The sign form.** For odd `h`, `e(h n²/2p) = (-1)^n ψ(2⁻¹ h n²)`. -/
theorem sign_form (hp2 : p ≠ 2) (h n : ℕ) (hh : h % 2 = 1) :
    cexp (2 * Real.pi * I * (((h * n ^ 2 : ℕ) : ℂ) / (2 * p))) = (-1 : ℂ) ^ n * ψ p ((2 : ZMod p)⁻¹ * h * n ^ 2) := by
  have hpo : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [inv_two_eq hp2]
  have hc : (((p + 1) / 2 : ℕ) : ZMod p) * h * n ^ 2 = (((((p + 1) / 2) * (h * n ^ 2) : ℕ) : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [hc, ZMod.stdAddChar_coe]
  have h2 : (((p + 1) / 2 : ℕ) : ℂ) = ((p : ℂ) + 1) / 2 := by
    have : 2 * ((p + 1) / 2) = p + 1 := by omega
    have h' := congrArg (fun x : ℕ => (x : ℂ)) this
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h'
    linear_combination h' / 2
  have hcast : (((((p + 1) / 2) * (h * n ^ 2) : ℕ) : ℤ) : ℂ) = ((p : ℂ) + 1) / 2 * ((h * n ^ 2 : ℕ) : ℂ) := by
    rw [Int.cast_natCast, Nat.cast_mul (((p + 1) / 2)), h2]
  rw [hcast]
  have hpar : (-1 : ℂ) ^ (h * n ^ 2) = (-1) ^ n := by
    rw [neg_one_pow_eq_pow_mod_two (n := h * n ^ 2), neg_one_pow_eq_pow_mod_two (n := n)]
    congr 1
    rw [Nat.mul_mod, hh, one_mul, Nat.mod_mod, Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> rw [e]
  have hE : cexp (((h * n ^ 2 : ℕ) : ℂ) * (Real.pi * I)) = (-1) ^ n := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I, hpar]
  generalize hHc : ((h * n ^ 2 : ℕ) : ℂ) = Hc at hE
  have hsplit : 2 * (Real.pi : ℂ) * I * (((p : ℂ) + 1) / 2 * Hc) / p =
      2 * Real.pi * I * (Hc / (2 * p)) + Hc * (Real.pi * I) := by
    field_simp; ring
  have hsq : ((-1 : ℂ) ^ n) * ((-1) ^ n) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [hsplit, Complex.exp_add, hE]
  linear_combination (-cexp (2 * Real.pi * I * (Hc / (2 * p)))) * hsq

/-- For odd `h`, `S(h)` is the incomplete Gauss sum `∑_{n ≤ (p-1)/2} e(h n²/2p)`. -/
theorem S_eq_gauss (hp2 : p ≠ 2) (h : ℕ) (hh : h % 2 = 1) :
    ∑ n ∈ Icc 1 ((p - 1) / 2), cexp (2 * Real.pi * I * (((h * n ^ 2 : ℕ) : ℂ) / (2 * p))) = S p h := by
  unfold S; exact sum_congr rfl fun n _ => sign_form hp2 h n hh

lemma psi_neg (x : ZMod p) : ψ p (-x) = conj (ψ p x) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

/-- `S(-a) = conj S(a)`. -/
theorem S_neg (a : ZMod p) : S p (-a) = conj (S p a) := by
  unfold S; rw [map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul (starRingEnd ℂ), map_pow, map_neg, map_one, ← psi_neg]; congr 2; ring

/-- `y(-a) = -y(a)`. -/
theorem y_neg (a : ZMod p) : y p (-a) = -y p a := by
  unfold y; rw [S_neg, conj_im, neg_div]

/-- **Odd moments vanish.** For odd `k` and any dilations `j_i`, `∑_a ∏_i y(j_i a) = 0`. -/
theorem odd_moment {k : ℕ} (hk : Odd k) (j : Fin k → ZMod p) : ∑ a : ZMod p, ∏ i, y p (j i * a) = 0 := by
  have h := Fintype.sum_equiv (Equiv.neg (ZMod p)) (fun a => ∏ i, y p (j i * a)) (fun a => ∏ i, y p (j i * -a))
    (fun a => by simp)
  have h2 : ∀ a : ZMod p, ∏ i, y p (j i * -a) = -∏ i, y p (j i * a) := by
    intro a
    simp_rw [mul_neg, y_neg, prod_neg, card_univ, Fintype.card_fin, hk.neg_one_pow, neg_one_mul]
  simp_rw [h2, sum_neg_distrib] at h
  linarith

/-- **The Fourier coefficients.** `∑_a S(a) χ⁻¹(a) = χ⁻¹(2) τ(χ⁻¹) H(χ²)`. -/
theorem fourier_coeff (hp2 : p ≠ 2) (χ : MulChar (ZMod p) ℂ) :
    ∑ a : ZMod p, S p a * χ⁻¹ a = χ⁻¹ 2 * gaussSum χ⁻¹ (ψ p) * H p (χ ^ 2) := by
  unfold S H
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  simp only [mem_Icc] at hn
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hu : (2 : ZMod p)⁻¹ * (n : ZMod p) ^ 2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (two_ne_zero_zmod hp2)) (pow_ne_zero 2 hn0)
  set u := (2 : ZMod p)⁻¹ * (n : ZMod p) ^ 2
  have hg := gaussSum_mulShift χ⁻¹ (ψ p) (Units.mk0 u hu)
  have hs : ∑ a : ZMod p, ψ p ((2 : ZMod p)⁻¹ * a * (n : ZMod p) ^ 2) * χ⁻¹ a = gaussSum χ⁻¹ (AddChar.mulShift (ψ p) u) := by
    unfold gaussSum
    refine sum_congr rfl fun a _ => ?_
    rw [AddChar.mulShift_apply, mul_comm]; congr 2; ring
  rw [show ∑ a : ZMod p, (-1 : ℂ) ^ n * ψ p ((2 : ZMod p)⁻¹ * a * (n : ZMod p) ^ 2) * χ⁻¹ a =
      (-1 : ℂ) ^ n * ∑ a : ZMod p, ψ p ((2 : ZMod p)⁻¹ * a * (n : ZMod p) ^ 2) * χ⁻¹ a by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring]
  rw [hs]
  have hinv : χ⁻¹ u * χ u = 1 := by
    rw [MulChar.inv_apply', ← map_mul, inv_mul_cancel₀ hu, map_one]
  have hval : χ u = χ⁻¹ 2 * (χ ^ 2) n := by
    simp only [u, map_mul, map_pow, MulChar.inv_apply', MulChar.pow_apply' χ two_ne_zero]
  have key : gaussSum χ⁻¹ (AddChar.mulShift (ψ p) u) = χ u * gaussSum χ⁻¹ (ψ p) := by
    simp only [Units.val_mk0] at hg
    rw [← hg, ← mul_assoc, mul_comm (χ u), hinv, one_mul]
  rw [key, hval]; ring

end DilateRule
