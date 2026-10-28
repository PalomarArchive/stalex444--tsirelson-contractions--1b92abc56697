module

public import Mathlib

@[expose] public section

/-!
# The exact CHSH constants for involutions (port of the author's `PdtTsirelsonExact`)

This file re-proves, at the Mathlib pin of this package, the involution-level results of
the author's registered entry PALOMAR-2026-08-19-000007
(https://palomar-registry.org/entry.html?id=PALOMAR-2026-08-19-000007; stalex444/pdt-lean,
`PdtTsirelsonExact.lean`).  The mathematics and the proof route
are those of that entry (the Landau/Tsirelson C*-argument: `T` self-adjoint,
`T² = 4 + [A₀,A₁][B₁,B₀]`, each generator of norm 1, so `‖T‖² = ‖T²‖ ≤ 8`); names are kept,
prefixed by this package's namespace.

Two small sharpenings are made here so that the transfer to contractions needs no
`Nontrivial` hypothesis (the empty index type must be allowed downstream):

* `norm_one_le_one` — in any C*-normed ring `‖1‖ ≤ 1` (it is `0` or `1`);
* `norm_le_one_of_selfAdjoint_involution`, `chsh_norm_le`, `chsh_norm_le_two_of_comm` — the
  `≤` forms, valid without `Nontrivial`.

The exact-constant forms (`norm_eq_one_of_selfAdjoint_involution`, `chsh_norm_of_comm` with
`= 2`, `noncomm_of_chsh_norm_gt_two`) are stated as in that file.
-/

namespace TsirelsonContractions

/-! ## Ring-level identities (no norm, no order) -/

section RingIdentities

variable {R : Type*} [Ring R] [StarRing R] {A₀ A₁ B₀ B₁ : R}

/-- The CHSH operator of any CHSH tuple is self-adjoint (`PDT.chsh_sa` in
PALOMAR-2026-08-19-000007). -/
theorem chsh_sa (h : IsCHSHTuple A₀ A₁ B₀ B₁) :
    star (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)
      = A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ := by
  rw [star_sub, star_add, star_add, star_mul, star_mul, star_mul, star_mul,
    h.A₀_sa, h.A₁_sa, h.B₀_sa, h.B₁_sa,
    ← h.A₀B₀_commutes, ← h.A₀B₁_commutes, ← h.A₁B₀_commutes, ← h.A₁B₁_commutes]

/-- **The CHSH square identity** (`PDT.chsh_mul_self` in PALOMAR-2026-08-19-000007): for any CHSH tuple in any
\*-ring, `T² = 4 + [A₀,A₁]·[B₁,B₀]`. -/
theorem chsh_mul_self (h : IsCHSHTuple A₀ A₁ B₀ B₁) :
    (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)
      = 4 + (A₀ * A₁ - A₁ * A₀) * (B₁ * B₀ - B₀ * B₁) := by
  have sA₀ : A₀ * A₀ = 1 := by rw [← sq]; exact h.A₀_inv
  have sA₁ : A₁ * A₁ = 1 := by rw [← sq]; exact h.A₁_inv
  have sB₀ : B₀ * B₀ = 1 := by rw [← sq]; exact h.B₀_inv
  have sB₁ : B₁ * B₁ = 1 := by rw [← sq]; exact h.B₁_inv
  have key : ∀ a b c d : R, c * b = b * c → a * b * (c * d) = a * c * (b * d) := by
    intro a b c d hcb
    calc a * b * (c * d) = a * (b * c) * d := by noncomm_ring
      _ = a * (c * b) * d := by rw [← hcb]
      _ = a * c * (b * d) := by noncomm_ring
  calc
    (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)
        = A₀ * B₀ * (A₀ * B₀) + A₀ * B₀ * (A₀ * B₁) + A₀ * B₀ * (A₁ * B₀)
            - A₀ * B₀ * (A₁ * B₁)
          + (A₀ * B₁ * (A₀ * B₀) + A₀ * B₁ * (A₀ * B₁) + A₀ * B₁ * (A₁ * B₀)
            - A₀ * B₁ * (A₁ * B₁))
          + (A₁ * B₀ * (A₀ * B₀) + A₁ * B₀ * (A₀ * B₁) + A₁ * B₀ * (A₁ * B₀)
            - A₁ * B₀ * (A₁ * B₁))
          - (A₁ * B₁ * (A₀ * B₀) + A₁ * B₁ * (A₀ * B₁) + A₁ * B₁ * (A₁ * B₀)
            - A₁ * B₁ * (A₁ * B₁)) := by noncomm_ring
    _ = A₀ * A₀ * (B₀ * B₀) + A₀ * A₀ * (B₀ * B₁) + A₀ * A₁ * (B₀ * B₀)
            - A₀ * A₁ * (B₀ * B₁)
          + (A₀ * A₀ * (B₁ * B₀) + A₀ * A₀ * (B₁ * B₁) + A₀ * A₁ * (B₁ * B₀)
            - A₀ * A₁ * (B₁ * B₁))
          + (A₁ * A₀ * (B₀ * B₀) + A₁ * A₀ * (B₀ * B₁) + A₁ * A₁ * (B₀ * B₀)
            - A₁ * A₁ * (B₀ * B₁))
          - (A₁ * A₀ * (B₁ * B₀) + A₁ * A₀ * (B₁ * B₁) + A₁ * A₁ * (B₁ * B₀)
            - A₁ * A₁ * (B₁ * B₁)) := by
        rw [key A₀ B₀ A₀ B₀ h.A₀B₀_commutes, key A₀ B₀ A₀ B₁ h.A₀B₀_commutes,
          key A₀ B₀ A₁ B₀ h.A₁B₀_commutes, key A₀ B₀ A₁ B₁ h.A₁B₀_commutes,
          key A₀ B₁ A₀ B₀ h.A₀B₁_commutes, key A₀ B₁ A₀ B₁ h.A₀B₁_commutes,
          key A₀ B₁ A₁ B₀ h.A₁B₁_commutes, key A₀ B₁ A₁ B₁ h.A₁B₁_commutes,
          key A₁ B₀ A₀ B₀ h.A₀B₀_commutes, key A₁ B₀ A₀ B₁ h.A₀B₀_commutes,
          key A₁ B₀ A₁ B₀ h.A₁B₀_commutes, key A₁ B₀ A₁ B₁ h.A₁B₀_commutes,
          key A₁ B₁ A₀ B₀ h.A₀B₁_commutes, key A₁ B₁ A₀ B₁ h.A₀B₁_commutes,
          key A₁ B₁ A₁ B₀ h.A₁B₁_commutes, key A₁ B₁ A₁ B₁ h.A₁B₁_commutes]
    _ = 4 + (A₀ * A₁ - A₁ * A₀) * (B₁ * B₀ - B₀ * B₁) := by
        rw [sA₀, sA₁, sB₀, sB₁, show (4 : R) = 1 + 1 + 1 + 1 by norm_num]
        noncomm_ring

end RingIdentities

/-! ## Norm-level results in a C*-normed ring -/

section CStarNorm

variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]

/-- In a C*-normed ring, `‖1‖ ≤ 1` (indeed `‖1‖ ∈ {0, 1}`); no `Nontrivial` needed. -/
theorem norm_one_le_one : ‖(1 : R)‖ ≤ 1 := by
  have h : ‖(1 : R)‖ * ‖(1 : R)‖ = ‖(1 : R)‖ := by
    rw [← CStarRing.norm_star_mul_self (x := (1 : R)), star_one, one_mul]
  nlinarith [norm_nonneg (1 : R)]

/-- `‖(4 : R)‖ ≤ 4` in a C*-normed ring (no algebra structure needed). -/
theorem norm_four_le : ‖(4 : R)‖ ≤ 4 := by
  have h4 : (4 : R) = 1 + 1 + 1 + 1 := by norm_num
  rw [h4]
  have h1 := norm_one_le_one (R := R)
  calc ‖(1 : R) + 1 + 1 + 1‖ ≤ ‖(1 : R) + 1 + 1‖ + ‖(1 : R)‖ := norm_add_le _ _
    _ ≤ ‖(1 : R) + 1‖ + ‖(1 : R)‖ + ‖(1 : R)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(1 : R)‖ + ‖(1 : R)‖ + ‖(1 : R)‖ + ‖(1 : R)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 4 := by linarith

/-- A self-adjoint involution in a C*-normed ring has norm at most 1 (no `Nontrivial`). -/
theorem norm_le_one_of_selfAdjoint_involution {a : R}
    (hsa : star a = a) (hinv : a ^ 2 = 1) : ‖a‖ ≤ 1 := by
  have hsq : ‖a‖ * ‖a‖ = ‖(1 : R)‖ := by
    rw [← CStarRing.norm_star_mul_self (x := a), hsa, ← sq, hinv]
  have h1 := norm_one_le_one (R := R)
  nlinarith [norm_nonneg a]

/-- A self-adjoint involution in a nontrivial C*-normed ring has norm exactly 1
(`PDT.norm_eq_one_of_selfAdjoint_involution` in PALOMAR-2026-08-19-000007). -/
theorem norm_eq_one_of_selfAdjoint_involution [Nontrivial R] {a : R}
    (hsa : star a = a) (hinv : a ^ 2 = 1) : ‖a‖ = 1 := by
  have hsq : ‖a‖ * ‖a‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self (x := a), hsa, ← sq, hinv, CStarRing.norm_one]
  rcases mul_self_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg a]

variable {A₀ A₁ B₀ B₁ : R}

/-- Each intra-party commutator of a CHSH tuple has norm at most 2. -/
theorem norm_commutator_le_two (h : IsCHSHTuple A₀ A₁ B₀ B₁) :
    ‖A₀ * A₁ - A₁ * A₀‖ ≤ 2 ∧ ‖B₁ * B₀ - B₀ * B₁‖ ≤ 2 := by
  have nA₀ := norm_le_one_of_selfAdjoint_involution h.A₀_sa h.A₀_inv
  have nA₁ := norm_le_one_of_selfAdjoint_involution h.A₁_sa h.A₁_inv
  have nB₀ := norm_le_one_of_selfAdjoint_involution h.B₀_sa h.B₀_inv
  have nB₁ := norm_le_one_of_selfAdjoint_involution h.B₁_sa h.B₁_inv
  constructor
  · calc ‖A₀ * A₁ - A₁ * A₀‖ ≤ ‖A₀ * A₁‖ + ‖A₁ * A₀‖ := norm_sub_le _ _
      _ ≤ ‖A₀‖ * ‖A₁‖ + ‖A₁‖ * ‖A₀‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  · calc ‖B₁ * B₀ - B₀ * B₁‖ ≤ ‖B₁ * B₀‖ + ‖B₀ * B₁‖ := norm_sub_le _ _
      _ ≤ ‖B₁‖ * ‖B₀‖ + ‖B₀‖ * ‖B₁‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num

/-- **Tsirelson's inequality in norm form, for every CHSH tuple** (`PDT.chsh_norm_le` in
PALOMAR-2026-08-19-000007; here without `Nontrivial`): `‖T‖ ≤ 2√2`. -/
theorem chsh_norm_le (h : IsCHSHTuple A₀ A₁ B₀ B₁) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 * Real.sqrt 2 := by
  obtain ⟨hcommA, hcommB⟩ := norm_commutator_le_two h
  have hTsq : ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖
      * ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 8 := by
    calc ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖
          * ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖
        = ‖star (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)
            * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)‖ :=
          CStarRing.norm_star_mul_self.symm
      _ = ‖(4 : R) + (A₀ * A₁ - A₁ * A₀) * (B₁ * B₀ - B₀ * B₁)‖ := by
          rw [chsh_sa h, chsh_mul_self h]
      _ ≤ ‖(4 : R)‖ + ‖(A₀ * A₁ - A₁ * A₀) * (B₁ * B₀ - B₀ * B₁)‖ := norm_add_le _ _
      _ ≤ 4 + ‖A₀ * A₁ - A₁ * A₀‖ * ‖B₁ * B₀ - B₀ * B₁‖ :=
          add_le_add norm_four_le (norm_mul_le _ _)
      _ ≤ 4 + 2 * 2 :=
          add_le_add le_rfl (mul_le_mul hcommA hcommB (norm_nonneg _) (by norm_num))
      _ = 8 := by norm_num
  nlinarith [norm_nonneg (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁),
    Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

set_option linter.unusedSectionVars false in
/-- If either party commutes, `T² = 4` (the commutator product in `chsh_mul_self` vanishes). -/
theorem chsh_mul_self_of_comm (h : IsCHSHTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)
      * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) = 4 := by
  rcases hcomm with hA | hB
  · rw [chsh_mul_self h, hA, sub_self, zero_mul, add_zero]
  · rw [chsh_mul_self h, hB, sub_self, mul_zero, add_zero]

/-- **The classical CHSH bound under a commuting party, `≤` form** (no `Nontrivial`):
`‖T‖ ≤ 2`. -/
theorem chsh_norm_le_two_of_comm (h : IsCHSHTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 := by
  have hsq : ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖
      * ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 4 := by
    rw [← CStarRing.norm_star_mul_self, chsh_sa h, chsh_mul_self_of_comm h hcomm]
    exact norm_four_le
  nlinarith [norm_nonneg (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)]

/-- **The classical CHSH constant, exactly** (`PDT.chsh_norm_of_comm` in
PALOMAR-2026-08-19-000007): in a nontrivial
C*-normed ring, if either party's observables commute, `‖T‖ = 2`. -/
theorem chsh_norm_of_comm [Nontrivial R] [NormedAlgebra ℝ R] (h : IsCHSHTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ = 2 := by
  have h4 : ‖(4 : R)‖ = 4 := by
    have h4' : (4 : R) = (4 : ℝ) • (1 : R) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
    rw [h4', norm_smul, CStarRing.norm_one, Real.norm_ofNat, mul_one]
  have hsq : ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖
      * ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ = 4 := by
    rw [← CStarRing.norm_star_mul_self, chsh_sa h, chsh_mul_self_of_comm h hcomm, h4]
  exact (mul_self_inj (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
    (hsq.trans (by norm_num))

/-- **Necessity of noncommutativity** (`PDT.noncomm_of_chsh_norm_gt_two` in
PALOMAR-2026-08-19-000007; here without `Nontrivial`): any CHSH tuple with `‖T‖ > 2` is
noncommuting in **both** parties. -/
theorem noncomm_of_chsh_norm_gt_two (h : IsCHSHTuple A₀ A₁ B₀ B₁)
    (hgt : 2 < ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖) :
    A₀ * A₁ ≠ A₁ * A₀ ∧ B₀ * B₁ ≠ B₁ * B₀ := by
  constructor
  · intro hA
    exact absurd (chsh_norm_le_two_of_comm h (Or.inl hA)) (not_le.mpr hgt)
  · intro hB
    exact absurd (chsh_norm_le_two_of_comm h (Or.inr hB)) (not_le.mpr hgt)

end CStarNorm

end TsirelsonContractions
