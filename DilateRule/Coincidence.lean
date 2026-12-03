module

public import DilateRule.TwoAdic

public section

/-! # Vanishing of coincidence sums and the second-order constants -/

open Finset

namespace DilateRule

lemma mem_odd_box {k Y : ℕ} {b : Fin k → ℕ} (hb : b ∈ Fintype.piFinset (fun _ : Fin k => (Icc 1 Y).filter Odd)) (i : Fin k) :
    1 ≤ b i ∧ Odd (b i) := by
  have := Fintype.mem_piFinset.1 hb i
  simp only [mem_filter, mem_Icc] at this
  exact ⟨this.1.1, this.2⟩

/-- **The vanishing criterion.** If `k ≥ 1`, the `j_i` are odd, and every sign vector `t` with `∑ t_i j_i ≡ 0 (mod 8)`
has all signs equal, then every truncated coincidence sum of `j` vanishes. -/
theorem coinc_eq_zero {k : ℕ} (hk : 0 < k) (j : Fin k → ℕ) (hj : ∀ i, Odd (j i))
    (hmix : ∀ t : Fin k → ℤ, (∀ i, t i = 1 ∨ t i = -1) → (∑ i, t i * j i ≡ 0 [ZMOD 8]) →
      (∀ i, t i = 1) ∨ (∀ i, t i = -1))
    (s : Fin k → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (Y : ℕ) : coinc j s Y = 0 := by
  unfold coinc
  refine sum_eq_zero fun b hb => ?_
  rw [ite_eq_right]
  intro h
  have hbo := mem_odd_box hb
  have hjq : ∀ i, ((j i : ℤ) : ℚ) = (j i : ℚ) := fun i => by push_cast; rfl
  have h' : ∑ i, ((s i : ℤ) : ℚ) * (((b i : ℤ)) : ℚ) ^ 2 / ((j i : ℤ) : ℚ) = 0 := by
    simpa using h
  obtain ⟨h8, -⟩ := two_adic s (fun i => (b i : ℤ)) (fun i => (j i : ℤ)) hs
    (fun i => by have := (hbo i).2; exact_mod_cast this.natCast) (fun i => (hj i).natCast) h'
  have hpos : ∀ i, 0 < (b i : ℚ) ^ 2 / (j i : ℚ) := by
    intro i
    have h1 : (0 : ℚ) < b i := by exact_mod_cast (hbo i).1
    have h2 : (0 : ℚ) < j i := by exact_mod_cast (hj i).pos
    positivity
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  rcases hmix s hs h8 with hall | hall
  · have : 0 < ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ) := by
      refine sum_pos (fun i _ => ?_) hne
      rw [hall i, Int.cast_one, one_mul]; exact hpos i
    linarith
  · have : ∑ i, (s i : ℚ) * (b i : ℚ) ^ 2 / (j i : ℚ) < 0 := by
      refine sum_neg (fun i _ => ?_) hne
      rw [hall i]; push_cast; rw [neg_one_mul, neg_div]; exact neg_neg_of_pos (hpos i)
    linarith

/-- **The corrected sub-rule.** For `q ≡ 5 (mod 8)`, every truncated coincidence sum of `(1, 1, 1, q)` vanishes; so
`c(1, 1, 1, q) = 0`. -/
theorem coinc_one_one_one (q : ℕ) (hq : q % 8 = 5) (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (Y : ℕ) :
    coinc ![1, 1, 1, q] s Y = 0 := by
  refine coinc_eq_zero (by norm_num) _ ?_ ?_ s hs Y
  · intro i; fin_cases i <;> simp [Nat.odd_iff, hq] <;> omega
  · intro t ht h8
    have e : ∑ i, t i * (((![1, 1, 1, q] : Fin 4 → ℕ) i : ℕ) : ℤ) = t 0 + t 1 + t 2 + t 3 * q := by
      simp [Fin.sum_univ_four]
    rw [e] at h8
    unfold Int.ModEq at h8
    have hq' : (q : ℤ) % 8 = 5 := by exact_mod_cast hq
    rcases ht 0 with h0 | h0 <;> rcases ht 1 with h1 | h1 <;> rcases ht 2 with h2 | h2 <;>
      rcases ht 3 with h3 | h3 <;> rw [h0, h1, h2, h3] at h8 <;>
      first
      | (left; intro i; fin_cases i <;> assumption)
      | (right; intro i; fin_cases i <;> assumption)
      | omega

/-- For `j` not a perfect square, every truncated coincidence sum of `(1, j)` vanishes. -/
theorem coinc_two_nonsquare (j : ℕ) (hj : ¬ IsSquare j) (s : Fin 2 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (Y : ℕ) :
    coinc ![1, j] s Y = 0 := by
  unfold coinc
  refine sum_eq_zero fun b hb => ?_
  rw [ite_eq_right]
  intro h
  have hbo := mem_odd_box hb
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, div_one] at h
  have hj0 : j ≠ 0 := fun h0 => hj ⟨0, by simp [h0]⟩
  have hjq : (0 : ℚ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
  have hb0 : (0 : ℚ) < b 0 := by exact_mod_cast (hbo 0).1
  have hb1 : (0 : ℚ) < b 1 := by exact_mod_cast (hbo 1).1
  have key : (j : ℚ) * (b 0 : ℚ) ^ 2 = (b 1 : ℚ) ^ 2 := by
    rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rw [h0, h1] at h <;> push_cast at h
    · have : 0 < (b 0 : ℚ) ^ 2 + (b 1 : ℚ) ^ 2 / j := by positivity
      exfalso; simp only [one_mul, neg_one_mul, neg_div] at h; linarith
    · field_simp at h; linarith
    · field_simp at h; linarith
    · have : 0 < (b 0 : ℚ) ^ 2 + (b 1 : ℚ) ^ 2 / j := by positivity
      exfalso; simp only [one_mul, neg_one_mul, neg_div] at h; linarith
  apply hj
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨(b 1 : ℚ) / b 0, ?_⟩
  field_simp; linarith [key]

/-- For `m ≥ 1`, the coincidences of `(1, m²)` are the pairs `b₂ = m b₁`. -/
theorem coinc_two_square (m b₁ b₂ : ℕ) (hm : 0 < m) :
    (b₁ : ℚ) ^ 2 / 1 - (b₂ : ℚ) ^ 2 / ((m ^ 2 : ℕ) : ℚ) = 0 ↔ b₂ = m * b₁ := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  push_cast
  constructor
  · intro h
    have h2 : ((b₂ : ℚ)) ^ 2 = ((m * b₁ : ℕ) : ℚ) ^ 2 := by push_cast; field_simp at h; linarith
    have := (sq_eq_sq₀ (by positivity) (by positivity)).1 h2
    exact_mod_cast this
  · intro h; rw [h]; push_cast; field_simp; ring

/-- `∑_{b odd} 1/b² = π²/8`. -/
theorem hasSum_odd_inv_sq :
    HasSum (fun b : ℕ => if Odd b then 1 / (b : ℝ) ^ 2 else 0) (Real.pi ^ 2 / 8) := by
  have hall := hasSum_zeta_two
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2
  have heven : HasSum (fun b : ℕ => if Even b then f b else 0) (Real.pi ^ 2 / 24) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · have : (fun n : ℕ => if Even n then f n else 0) ∘ (fun n => 2 * n) = fun n => (1 / 4) * f n := by
        ext n; simp only [Function.comp, even_two_mul, ite_true, f]; push_cast; field_simp; ring
      rw [this]
      convert hall.mul_left (1 / 4) using 1; ring
    · intro x hx
      simp only [Set.mem_range, not_exists] at hx
      rw [ite_eq_right]; rintro ⟨r, rfl⟩; exact hx r (by ring)
  convert hall.sub heven using 1
  · ext b; by_cases h : Odd b
    · rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.2 h), sub_zero]
    · rw [ite_eq_right h, ite_eq_left (Nat.not_odd_iff_even.1 h), sub_self]
  · ring

/-- **The second-order constant.** For odd `m`, `(2/π²) ∑_{b odd} χ₄(b) χ₄(mb)/(b · mb) = χ₄(m)/(4m)`; so
`lim E y₁ y_{m²} = χ₄(m)/(4m)`, and `lim E y² = 1/4`. -/
theorem second_order (m : ℕ) (hm : Odd m) :
    HasSum (fun b : ℕ => if Odd b then
        2 / Real.pi ^ 2 * (((ZMod.χ₄ (b : ZMod 4) * ZMod.χ₄ ((m * b : ℕ) : ZMod 4) : ℤ) : ℝ) / ((b : ℝ) * (m * b : ℕ)))
        else 0)
      (((ZMod.χ₄ (m : ZMod 4) : ℤ) : ℝ) / (4 * m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hterm : (fun b : ℕ => if Odd b then
        2 / Real.pi ^ 2 * (((ZMod.χ₄ (b : ZMod 4) * ZMod.χ₄ ((m * b : ℕ) : ZMod 4) : ℤ) : ℝ) / ((b : ℝ) * (m * b : ℕ)))
        else 0) =
      fun b : ℕ => (2 / Real.pi ^ 2 * (((ZMod.χ₄ (m : ZMod 4) : ℤ) : ℝ) / m)) * (if Odd b then 1 / (b : ℝ) ^ 2 else 0) := by
    ext b
    by_cases hb : Odd b
    · rw [ite_eq_left hb, ite_eq_left hb]
      have hsq : ZMod.χ₄ (b : ZMod 4) * ZMod.χ₄ (b : ZMod 4) = 1 := by
        rw [← map_mul, ← sq]
        have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by obtain ⟨t, ht⟩ := hb; omega
        rw [show ((b : ZMod 4)) ^ 2 = ((b ^ 2 : ℕ) : ZMod 4) by push_cast; ring, ZMod.χ₄_nat_mod_four,
          Nat.pow_mod]
        rcases hb4 with h | h <;> rw [h] <;> decide
      have hmul : ZMod.χ₄ ((m * b : ℕ) : ZMod 4) = ZMod.χ₄ (m : ZMod 4) * ZMod.χ₄ (b : ZMod 4) := by
        push_cast; rw [map_mul]
      rw [hmul, show ZMod.χ₄ (b : ZMod 4) * (ZMod.χ₄ (m : ZMod 4) * ZMod.χ₄ (b : ZMod 4)) =
        ZMod.χ₄ (m : ZMod 4) * (ZMod.χ₄ (b : ZMod 4) * ZMod.χ₄ (b : ZMod 4)) by ring, hsq, mul_one]
      have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
      push_cast; field_simp
    · rw [ite_eq_right hb, ite_eq_right hb, mul_zero]
  rw [hterm]
  convert hasSum_odd_inv_sq.mul_left (2 / Real.pi ^ 2 * (((ZMod.χ₄ (m : ZMod 4) : ℤ) : ℝ) / m)) using 1
  field_simp; ring

end DilateRule
