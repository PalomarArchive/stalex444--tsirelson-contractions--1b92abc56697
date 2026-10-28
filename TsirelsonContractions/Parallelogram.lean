module

public import Mathlib

@[expose] public section

/-!
# S1 — The parallelogram bound for the CHSH operator of four contractions

For bounded operators `A₀ A₁ B₀ B₁` on a complex inner-product space `H` (completeness not
needed; PSI's Lean statement assumes a Hilbert space), each of norm `≤ 1`
and with **no further hypothesis** (no self-adjointness, no commutation),

  `‖A₀ (B₀ + B₁) + A₁ (B₀ − B₁)‖ ≤ 2√2`.

## Attribution

This bound is folklore: it is the parallelogram law
`‖u + v‖² + ‖u − v‖² = 2‖u‖² + 2‖v‖²` applied to `u = B₀x`, `v = B₁x`, followed by
`(a + b)² ≤ 2(a² + b²)`.  A Lean formalization of it is PSI's
`VacuumBellSeparation.norm_chshOp_le_two_sqrt_two` (Physical Superintelligence, 2026-10-23,
Apache-2.0).  The proof below is written independently in this package (same mathematics,
restated).

Zero novelty is claimed for this file.
-/

namespace TsirelsonContractions

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A contraction does not increase the norm of any vector. -/
theorem norm_apply_le_of_norm_le_one {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) (x : H) :
    ‖A x‖ ≤ ‖x‖ :=
  (A.le_opNorm x).trans (by nlinarith [norm_nonneg x])

/-- For `u v` in an inner-product space, `(‖u + v‖ + ‖u − v‖)² ≤ 4 (‖u‖² + ‖v‖²)`
(parallelogram law plus `(a + b)² ≤ 2(a² + b²)`). -/
theorem sq_add_norm_add_norm_sub_le (u v : H) :
    (‖u + v‖ + ‖u - v‖) ^ 2 ≤ 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hpar := parallelogram_law_with_norm ℂ u v
  nlinarith [sq_nonneg (‖u + v‖ - ‖u - v‖)]

/-- **S1 (restated; folklore / PSI 2026).**  Four contractions on a complex inner-product
space (completeness is not needed) have CHSH operator norm at most `2√2`. -/
theorem chsh_norm_le_two_sqrt_two_of_contractions (A₀ A₁ B₀ B₁ : H →L[ℂ] H)
    (hA₀ : ‖A₀‖ ≤ 1) (hA₁ : ‖A₁‖ ≤ 1) (hB₀ : ‖B₀‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) :
    ‖A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)‖ ≤ 2 * Real.sqrt 2 := by
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) x = A₀ (B₀ x + B₁ x) + A₁ (B₀ x - B₁ x) := by
    simp
  rw [hx]
  have hu : ‖A₀ (B₀ x + B₁ x)‖ ≤ ‖B₀ x + B₁ x‖ := norm_apply_le_of_norm_le_one hA₀ _
  have hv : ‖A₁ (B₀ x - B₁ x)‖ ≤ ‖B₀ x - B₁ x‖ := norm_apply_le_of_norm_le_one hA₁ _
  have h0 : ‖B₀ x‖ ≤ ‖x‖ := norm_apply_le_of_norm_le_one hB₀ x
  have h1 : ‖B₁ x‖ ≤ ‖x‖ := norm_apply_le_of_norm_le_one hB₁ x
  have hsq : (‖B₀ x + B₁ x‖ + ‖B₀ x - B₁ x‖) ^ 2 ≤ (2 * Real.sqrt 2 * ‖x‖) ^ 2 := by
    have h8 : (2 * Real.sqrt 2 * ‖x‖) ^ 2 = 8 * ‖x‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [h8]
    have := sq_add_norm_add_norm_sub_le (B₀ x) (B₁ x)
    nlinarith [norm_nonneg (B₀ x), norm_nonneg (B₁ x), norm_nonneg x]
  have hsum : ‖B₀ x + B₁ x‖ + ‖B₀ x - B₁ x‖ ≤ 2 * Real.sqrt 2 * ‖x‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  calc ‖A₀ (B₀ x + B₁ x) + A₁ (B₀ x - B₁ x)‖
      ≤ ‖A₀ (B₀ x + B₁ x)‖ + ‖A₁ (B₀ x - B₁ x)‖ := norm_add_le _ _
    _ ≤ ‖B₀ x + B₁ x‖ + ‖B₀ x - B₁ x‖ := add_le_add hu hv
    _ ≤ 2 * Real.sqrt 2 * ‖x‖ := hsum

/-- The same bound in the expanded `A₀B₀ + A₀B₁ + A₁B₀ − A₁B₁` form used by the involution
theorems (`IsCHSHTuple` convention). -/
theorem chsh_norm_le_two_sqrt_two_of_contractions' (A₀ A₁ B₀ B₁ : H →L[ℂ] H)
    (hA₀ : ‖A₀‖ ≤ 1) (hA₁ : ‖A₁‖ ≤ 1) (hB₀ : ‖B₀‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 * Real.sqrt 2 := by
  have h := chsh_norm_le_two_sqrt_two_of_contractions A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  have e : A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁) = A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ := by
    noncomm_ring
  rwa [e] at h

end TsirelsonContractions
