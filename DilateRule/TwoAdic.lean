module

public import DilateRule.Dual

public section

/-! # The 2-adic constraint and the vanishing criterion -/

open Finset

namespace DilateRule

lemma odd_sq_zmod8 {x : ℤ} (hx : Odd x) : ((x : ZMod 8)) ^ 2 = 1 := by
  rw [← ZMod.intCast_mod x 8]
  obtain ⟨t, rfl⟩ := hx
  have h : (2 * t + 1) % 8 = 1 ∨ (2 * t + 1) % 8 = 3 ∨ (2 * t + 1) % 8 = 5 ∨ (2 * t + 1) % 8 = 7 := by omega
  simp only [Nat.cast_ofNat]
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- Clearing denominators: `∑ s_i b_i²/j_i = 0` gives `∑ s_i b_i² ∏_{l ≠ i} j_l = 0`. -/
lemma clear_denoms {k : ℕ} (s b j : Fin k → ℤ) (hj : ∀ i, j i ≠ 0)
    (h : ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ) = 0) :
    ∑ i, s i * b i ^ 2 * ∏ l ∈ univ.erase i, j l = 0 := by
  have hq : ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 * ∏ l ∈ univ.erase i, (j l : ℚ) = 0 := by
    have : (∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ)) * ∏ l, (j l : ℚ) =
        ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 * ∏ l ∈ univ.erase i, (j l : ℚ) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_prod_erase univ (fun l => (j l : ℚ)) (mem_univ i)]
      have : (j i : ℚ) ≠ 0 := by exact_mod_cast hj i
      field_simp
    rw [← this, h, zero_mul]
  exact_mod_cast hq

/-- **The 2-adic constraint.** If `b_i` and `j_i` are odd, `s_i = ±1` and `∑ s_i b_i²/j_i = 0`, then
`∑ s_i j_i ≡ 0 (mod 8)`, and `k - 2c + 2n ≡ 0 (mod 4)`, where `c` counts the `j_i ≡ 3 (mod 4)` and `n` the minus
signs. For even `k` the second statement is `n ≡ c + k/2 (mod 2)`. -/
theorem two_adic {k : ℕ} (s b j : Fin k → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hb : ∀ i, Odd (b i))
    (hj : ∀ i, Odd (j i)) (h : ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ) = 0) :
    (∑ i, s i * j i ≡ 0 [ZMOD 8]) ∧
      ((k : ℤ) - 2 * ((univ.filter fun i => j i % 4 = 3).card : ℤ) +
        2 * ((univ.filter fun i => s i = -1).card : ℤ) ≡ 0 [ZMOD 4]) := by
  have hj0 : ∀ i, j i ≠ 0 := fun i h0 => by have := hj i; rw [h0] at this; exact absurd this (by decide)
  have hint := clear_denoms s b j hj0 h
  -- reduce modulo 8
  have h8 : ((∑ i, s i * j i : ℤ) : ZMod 8) = 0 := by
    have hc := congrArg (fun x : ℤ => (x : ZMod 8)) hint
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_zero] at hc
    set P : ZMod 8 := ∏ l, (j l : ZMod 8)
    have hP : P ^ 2 = 1 := by simp only [P, ← prod_pow, odd_sq_zmod8 (hj _), prod_const_one]
    have herase : ∀ i, ∏ l ∈ univ.erase i, (j l : ZMod 8) = P * j i := by
      intro i
      have := mul_prod_erase univ (fun l => (j l : ZMod 8)) (mem_univ i)
      rw [show P = (j i : ZMod 8) * ∏ l ∈ univ.erase i, (j l : ZMod 8) from this.symm]
      linear_combination (-∏ l ∈ univ.erase i, (j l : ZMod 8)) * odd_sq_zmod8 (hj i)
    simp_rw [odd_sq_zmod8 (hb _), mul_one, herase] at hc
    have : P * ∑ i, (s i : ZMod 8) * j i = 0 := by rw [mul_sum]; rw [← hc]; exact sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, (s i : ZMod 8) * j i = P * (P * ∑ i, (s i : ZMod 8) * j i) := by
      rw [← mul_assoc, ← sq, hP, one_mul]
    push_cast; rw [h2, this, mul_zero]
  have hmod8 : ∑ i, s i * j i ≡ 0 [ZMOD 8] :=
    Int.modEq_zero_iff_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 h8)
  refine ⟨hmod8, ?_⟩
  -- reduce modulo 4
  have h4 : ((∑ i, s i * j i : ℤ) : ZMod 4) = 0 := by
    have : (4 : ℤ) ∣ ∑ i, s i * j i :=
      dvd_trans ⟨2, by norm_num⟩ (Int.modEq_zero_iff_dvd.1 hmod8)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 this
  have hterm : ∀ i, (s i : ZMod 4) * (j i : ZMod 4) =
      1 - 2 * (if s i = -1 then 1 else 0) - 2 * (if j i % 4 = 3 then 1 else 0) := by
    intro i
    have hj4 : j i % 4 = 1 ∨ j i % 4 = 3 := by have := hj i; obtain ⟨t, ht⟩ := this; omega
    have hjc : ((j i : ℤ) : ZMod 4) = ((j i % 4 : ℤ) : ZMod 4) := (ZMod.intCast_mod _ 4).symm
    rw [hjc]
    rcases hs i with h1 | h1 <;> rcases hj4 with h2 | h2 <;> simp [h1, h2] <;> decide
  have hsum : ((((k : ℤ) - 2 * ((univ.filter fun i => j i % 4 = 3).card : ℤ) -
      2 * ((univ.filter fun i => s i = -1).card : ℤ)) : ℤ) : ZMod 4) = 0 := by
    rw [← h4]; push_cast; rw [sum_congr rfl fun i _ => hterm i]
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sum_boole]
    ring
  have hd : (4 : ℤ) ∣ (k : ℤ) - 2 * ((univ.filter fun i => j i % 4 = 3).card : ℤ) -
      2 * ((univ.filter fun i => s i = -1).card : ℤ) := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 hsum
  refine Int.modEq_zero_iff_dvd.2 ?_
  have e : (k : ℤ) - 2 * ((univ.filter fun i => j i % 4 = 3).card : ℤ) +
      2 * ((univ.filter fun i => s i = -1).card : ℤ) =
      ((k : ℤ) - 2 * ((univ.filter fun i => j i % 4 = 3).card : ℤ) -
        2 * ((univ.filter fun i => s i = -1).card : ℤ)) + 4 * ((univ.filter fun i => s i = -1).card : ℤ) := by ring
  rw [e]; exact dvd_add hd (dvd_mul_right 4 _)

/-- **Small boxes.** If `N = ∑ s_i b_i² ∏_{l ≠ i} j_l` satisfies `|N| < p`, then `∑ s_i b_i² j_i⁻¹ = 0` in `ZMod p`
exactly when `∑ s_i b_i²/j_i = 0` in `ℚ`. -/
theorem small_coincidence {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (s b j : Fin k → ℤ) (hj : ∀ i, (j i : ZMod p) ≠ 0)
    (hsmall : |∑ i, s i * b i ^ 2 * ∏ l ∈ univ.erase i, j l| < p) :
    (∑ i, (s i : ZMod p) * (b i : ZMod p) ^ 2 * (j i : ZMod p)⁻¹ = 0) ↔
      ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ) = 0 := by
  set N := ∑ i, s i * b i ^ 2 * ∏ l ∈ univ.erase i, j l
  have hj0 : ∀ i, j i ≠ 0 := fun i h0 => hj i (by rw [h0, Int.cast_zero])
  have hPz : (∏ l, (j l : ZMod p)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hj i
  have hPq : (∏ l, (j l : ℚ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by exact_mod_cast hj0 i
  have hz : ((N : ℤ) : ZMod p) = (∏ l, (j l : ZMod p)) * ∑ i, (s i : ZMod p) * (b i : ZMod p) ^ 2 * (j i : ZMod p)⁻¹ := by
    simp only [N, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_prod, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_prod_erase univ (fun l => (j l : ZMod p)) (mem_univ i)]
    field_simp [hj i]
  have hq : ((N : ℤ) : ℚ) = (∏ l, (j l : ℚ)) * ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ) := by
    simp only [N, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_prod, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_prod_erase univ (fun l => (j l : ℚ)) (mem_univ i)]
    have : (j i : ℚ) ≠ 0 := by exact_mod_cast hj0 i
    field_simp
  have hN : ((N : ℤ) : ZMod p) = 0 ↔ N = 0 := by
    constructor
    · intro h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      exact Int.eq_zero_of_abs_lt_dvd h hsmall
    · intro h; rw [h, Int.cast_zero]
  rw [← mul_eq_zero_iff_left hPz, ← hz, hN, ← (mul_eq_zero_iff_left hPq), ← hq]
  exact_mod_cast Iff.rfl

end DilateRule
