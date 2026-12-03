module

public import DilateRule.Basic

public section

/-! # Orthogonality, the truncated dual form and the dilate mechanism -/

open Finset Complex

namespace DilateRule

variable {p : ℕ} [hp : Fact p.Prime]

lemma psi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod p) : ψ p (∑ i ∈ s, f i) = ∏ i ∈ s, ψ p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **The orthogonality kernel.** `∑_{a ≠ 0} ψ(a⁻¹ Z) = p [Z = 0] - 1`. -/
theorem kernel (Z : ZMod p) :
    ∑ a : ZMod p, (if a = 0 then 0 else ψ p (a⁻¹ * Z)) = if Z = 0 then (p : ℂ) - 1 else -1 := by
  have h1 : ∑ a : ZMod p, (if a = 0 then 0 else ψ p (a⁻¹ * Z)) = ∑ a : ZMod p, (if a = 0 then 0 else ψ p (a * Z)) :=
    Fintype.sum_bijective (fun a => a⁻¹) (Function.Involutive.bijective inv_inv) _ _
      (fun a => by simp only [inv_eq_zero])
  have h2 : ∑ a : ZMod p, (if a = 0 then 0 else ψ p (a * Z)) = ∑ a : ZMod p, ψ p (a * Z) - 1 := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), ← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
    simp only [ite_true, zero_mul, AddChar.map_zero_eq_one, add_zero]
    rw [add_sub_cancel_right]
    exact sum_congr rfl fun a ha => by rw [ite_eq_right (ne_of_mem_erase ha)]
  rw [h1, h2, AddChar.sum_mulShift Z (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> ring

/-- **Odd orthogonality.** `∑_χ (1 - χ(-1))/2 · χ(t) = ((p-1)/2) ([t = 1] - [t = -1])`. -/
theorem odd_orth (t : ZMod p) :
    ∑ χ : MulChar (ZMod p) ℂ, oddProj χ * χ t =
      ((p : ℂ) - 1) / 2 * ((if t = 1 then 1 else 0) - (if t = -1 then 1 else 0)) := by
  have hs : ∀ u : ZMod p, ∑ χ : MulChar (ZMod p) ℂ, χ u = if u = 1 then ((p : ℂ) - 1) else 0 := by
    intro u
    rw [DirichletCharacter.sum_characters_eq ℂ u, Nat.totient_prime hp.out]
    split_ifs <;> simp [Nat.cast_sub hp.out.one_le]
  have h : ∀ χ : MulChar (ZMod p) ℂ, oddProj χ * χ t = (χ t - χ (-t)) / 2 := by
    intro χ; unfold oddProj
    rw [show -t = -1 * t by ring, map_mul]; ring
  simp_rw [h, ← sum_div, sum_sub_distrib, hs, neg_eq_iff_eq_neg]
  split_ifs <;> ring

/-- The Legendre symbol `rho` has values `±1` off `0`. -/
lemma rho_sq {x : ZMod p} (hx : x ≠ 0) : rho p x * rho p x = 1 := by
  unfold rho
  simp only [MulChar.ringHomComp_apply]
  rw [← map_mul, ← sq, quadraticChar_sq_one hx, map_one]

lemma rho_inv (x : ZMod p) : rho p x⁻¹ = rho p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have h := rho_sq hx
    rw [← MulChar.inv_apply', MulChar.inv_apply_eq_inv', inv_eq_of_mul_eq_one_right h]

lemma rho_four (hp2 : p ≠ 2) : rho p 4 = 1 := by
  rw [show (4 : ZMod p) = 2 * 2 by norm_num]
  rw [map_mul]; exact rho_sq (two_ne_zero_zmod hp2)

/-- **The kernel of the dual form.** For `a, b ≠ 0`, with `X = b² (8a)⁻¹`,
`∑_χ (1-χ(-1))/2 · χ(8) τ(χ ρ) χ⁻¹(b)² χ(a) = ((p-1)/2) ρ(2a) (ψ(X) - ρ(-1) ψ(-X))`. -/
theorem dual_kernel (hp2 : p ≠ 2) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ χ : MulChar (ZMod p) ℂ, oddProj χ * χ 8 * gaussSum (χ * rho p) (ψ p) * (χ⁻¹ b) ^ 2 * χ a =
      ((p : ℂ) - 1) / 2 * rho p (2 * a) *
        (ψ p (b ^ 2 * (8 * a)⁻¹) - rho p (-1) * ψ p (-(b ^ 2 * (8 * a)⁻¹))) := by
  have h2 := two_ne_zero_zmod (p := p) hp2
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  set X := b ^ 2 * (8 * a)⁻¹
  -- expand the Gauss sum and collect the character values
  have hexp : ∀ χ : MulChar (ZMod p) ℂ, oddProj χ * χ 8 * gaussSum (χ * rho p) (ψ p) * (χ⁻¹ b) ^ 2 * χ a =
      ∑ x : ZMod p, rho p x * ψ p x * (oddProj χ * χ (8 * a * (b⁻¹) ^ 2 * x)) := by
    intro χ
    unfold gaussSum; rw [mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [MulChar.mul_apply, MulChar.inv_apply', map_mul, map_mul, map_mul, map_pow]; ring
  simp_rw [hexp]
  rw [sum_comm]
  simp_rw [← mul_sum, odd_orth]
  have hb' : b⁻¹ ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hb, one_pow]
  have e1 : ∀ x : ZMod p, (8 * a * (b⁻¹) ^ 2 * x = 1) ↔ x = X := by
    intro x; constructor
    · intro h; simp only [X]; rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero h8 ha)]
      linear_combination b ^ 2 * h - (8 * a * x) * hb'
    · intro h; rw [h]; simp only [X]; field_simp
  have e2 : ∀ x : ZMod p, (8 * a * (b⁻¹) ^ 2 * x = -1) ↔ x = -X := by
    intro x
    rw [show (8 * a * (b⁻¹) ^ 2 * x = -1) ↔ (8 * a * (b⁻¹) ^ 2 * (-x) = 1) from
      ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩, e1, neg_eq_iff_eq_neg]
  simp_rw [e1, e2, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
  rw [sum_ite_eq', sum_ite_eq']
  simp only [mem_univ, ite_true]
  -- the values of rho
  have hX : rho p X = rho p (2 * a) := by
    have hb2 : rho p (b ^ 2) = 1 := by rw [map_pow, sq, rho_sq hb]
    simp only [X]; rw [map_mul, hb2, one_mul, rho_inv, show (8 : ZMod p) * a = 4 * (2 * a) by ring, map_mul,
      rho_four hp2, one_mul]
  rw [show -X = -1 * X by ring, map_mul (rho p) (-1) X, hX, neg_one_mul]
  ring

/-- **The truncated dual form.** For `a ≠ 0`, a finite set `B` of integers prime to `p` and weights `w`,
`∑_χ odd χ(8) τ(χρ) (∑_{b∈B} w(b) χ⁻¹(b)²) χ(a) = ((p-1)/2) ρ(2a) ∑_{b∈B} w(b) (ψ(X_b) - ρ(-1) ψ(-X_b))`
with `X_b = b² (8a)⁻¹`. -/
theorem dual_form (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) (B : Finset ℕ) (hB : ∀ b ∈ B, (b : ZMod p) ≠ 0)
    (w : ℕ → ℂ) :
    ∑ χ : MulChar (ZMod p) ℂ, oddProj χ * χ 8 * gaussSum (χ * rho p) (ψ p) *
        (∑ b ∈ B, w b * (χ⁻¹ (b : ZMod p)) ^ 2) * χ a =
      ((p : ℂ) - 1) / 2 * rho p (2 * a) * ∑ b ∈ B, w b *
        (ψ p ((b : ZMod p) ^ 2 * (8 * a)⁻¹) - rho p (-1) * ψ p (-((b : ZMod p) ^ 2 * (8 * a)⁻¹))) := by
  have h : ∀ χ : MulChar (ZMod p) ℂ, oddProj χ * χ 8 * gaussSum (χ * rho p) (ψ p) *
      (∑ b ∈ B, w b * (χ⁻¹ (b : ZMod p)) ^ 2) * χ a =
      ∑ b ∈ B, w b * (oddProj χ * χ 8 * gaussSum (χ * rho p) (ψ p) * (χ⁻¹ (b : ZMod p)) ^ 2 * χ a) := by
    intro χ; rw [mul_sum, sum_mul]; exact sum_congr rfl fun b _ => by ring
  simp_rw [h]; rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [← mul_sum, dual_kernel hp2 ha (hB b hb)]; ring

/-- **The dilate mechanism.** For even `k` and any dilations `j_i` and any `b_i`, `s_i`,
`∑_{a ≠ 0} ∏_i ρ(2 j_i a) ψ(s_i b_i² (8 j_i a)⁻¹) = ρ(∏ j_i) (p [∑ s_i b_i² j_i⁻¹ = 0] - 1)`.
The dilations enter only through the symbol `ρ(∏ j_i)` and the frequencies `b_i²/j_i`. -/
theorem dilate_mechanism (hp2 : p ≠ 2) {k : ℕ} (hk : Even k) (j b s : Fin k → ZMod p) :
    ∑ a : ZMod p, (if a = 0 then 0 else ∏ i, rho p (2 * j i * a) * ψ p (s i * b i ^ 2 * (8 * j i * a)⁻¹)) =
      rho p (∏ i, j i) * (if ∑ i, s i * b i ^ 2 * (j i)⁻¹ = 0 then (p : ℂ) - 1 else -1) := by
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 (two_ne_zero_zmod hp2)
  set Z := ∑ i, s i * b i ^ 2 * (j i)⁻¹
  have hpt : ∀ a : ZMod p, a ≠ 0 → ∏ i, rho p (2 * j i * a) * ψ p (s i * b i ^ 2 * (8 * j i * a)⁻¹) =
      rho p (∏ i, j i) * ψ p (a⁻¹ * (8⁻¹ * Z)) := by
    intro a ha
    rw [prod_mul_distrib, ← psi_sum]
    have hr : ∏ i, rho p (2 * j i * a) = rho p (∏ i, j i) := by
      have : ∀ i, rho p (2 * j i * a) = rho p (j i) * rho p (2 * a) := by
        intro i; rw [← map_mul]; congr 1; ring
      have hpow : rho p (2 * a) ^ k = 1 := by
        obtain ⟨m, hm⟩ := hk
        rw [hm, ← two_mul, pow_mul, sq, rho_sq (mul_ne_zero (two_ne_zero_zmod hp2) ha), one_pow]
      simp_rw [this, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← map_prod, hpow, mul_one]
    rw [hr]; congr 2
    simp only [Z, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_inv, mul_inv]; ring
  have hsum : ∑ a : ZMod p, (if a = 0 then 0 else
        ∏ i, rho p (2 * j i * a) * ψ p (s i * b i ^ 2 * (8 * j i * a)⁻¹)) =
      ∑ a : ZMod p, rho p (∏ i, j i) * (if a = 0 then 0 else ψ p (a⁻¹ * (8⁻¹ * Z))) := by
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a = 0
    · simp [ha]
    · simp only [ha, ite_false]; exact hpt a ha
  rw [hsum]
  rw [← mul_sum, kernel]
  congr 1
  simp only [mul_eq_zero, inv_eq_zero, h8, false_or]

end DilateRule
