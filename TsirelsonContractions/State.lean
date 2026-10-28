module

public import Mathlib
public import TsirelsonContractions.Transfer

@[expose] public section

/-!
# S4 — The state corollary (the Summers–Werner normalization), matrix form

For a density matrix `ρ` (positive semidefinite, trace one) and a self-adjoint `T`,
`|Re tr(ρ T)| ≤ ‖T‖`.  Combined with S3 this gives, for every CHSH contraction tuple,

  `(1/2) · |Re tr(ρ T)| ≤ √2`,   and   `≤ 1` if either party commutes,

the matrix analogue of PSI's `chshValue_le_sqrt_two` / `bellCorrelation_le_sqrt_two`
(2026-10-23; the earlier matrix-level, Kronecker-form state bound is Lean-QIT's
`ContractionModel.value_le_two_mul_sqrt_two`, 2026-06-21, by a sum-of-squares certificate),
with the constant now coming from the author's involution theorems
(PALOMAR-2026-08-19-000007) through the dilation transfer.
Cross-commutation makes `T` self-adjoint, so `tr(ρ T)` is real
(`trace_mul_eq_re` / `trace_mul_chsh_real`).

Proof of the expectation bound: with `S = √ρ`, `S T S ≤ ‖T‖ · S S` (Mathlib's
`star_left_conjugate_le_norm_smul`), the trace is monotone on positive semidefinite
matrices, and `tr(S T S) = tr(ρ T)` by cyclicity.
-/

namespace TsirelsonContractions

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A **density matrix**: positive semidefinite with unit trace. -/
structure IsDensityMatrix (ρ : Matrix n n ℂ) : Prop where
  posSemidef : ρ.PosSemidef
  trace_eq_one : ρ.trace = 1

/-- The expectation of a self-adjoint `T` in a density matrix is at most `‖T‖`
(real part; upper bound). -/
theorem re_trace_mul_le_norm {ρ T : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hT : IsSelfAdjoint T) : (ρ * T).trace.re ≤ ‖T‖ := by
  have hρ0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  have hSS : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ0
  have hSsa : star (CFC.sqrt ρ) = CFC.sqrt ρ :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ)).star_eq
  have hle : star (CFC.sqrt ρ) * T * CFC.sqrt ρ ≤ ‖T‖ • (star (CFC.sqrt ρ) * CFC.sqrt ρ) :=
    CStarAlgebra.star_left_conjugate_le_norm_smul (CFC.sqrt ρ) T hT
  rw [hSsa, hSS] at hle
  have hpsd : (‖T‖ • ρ - CFC.sqrt ρ * T * CFC.sqrt ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have htr := hpsd.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_mul_cycle (CFC.sqrt ρ) T (CFC.sqrt ρ),
    hSS, hρ1] at htr
  have hre := (Complex.nonneg_iff.mp htr).1
  simp at hre
  linarith

/-- The expectation of a self-adjoint `T` in a density matrix is bounded by `‖T‖` in
absolute value. -/
theorem abs_re_trace_mul_le_norm {ρ T : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hT : IsSelfAdjoint T) : |(ρ * T).trace.re| ≤ ‖T‖ := by
  refine abs_le.mpr ⟨?_, re_trace_mul_le_norm hρ hρ1 hT⟩
  have h := re_trace_mul_le_norm hρ hρ1 hT.neg
  rw [norm_neg, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] at h
  linarith

omit [DecidableEq n] in
/-- The trace of a product of two self-adjoint matrices is real. -/
theorem trace_mul_eq_re {ρ T : Matrix n n ℂ} (hρ : IsSelfAdjoint ρ) (hT : IsSelfAdjoint T) :
    (((ρ * T).trace.re : ℝ) : ℂ) = (ρ * T).trace := by
  have h : star (ρ * T).trace = (ρ * T).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, hT.star_eq, hρ.star_eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp h

/-- Norm form of the expectation bound (the trace is real). -/
theorem norm_trace_mul_le_norm {ρ T : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hT : IsSelfAdjoint T) : ‖(ρ * T).trace‖ ≤ ‖T‖ := by
  rw [← trace_mul_eq_re (Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian) hT,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_re_trace_mul_le_norm hρ hρ1 hT

/-! ## The CHSH correlation of a state -/

/-- Cross-commutation makes the CHSH trace real: `tr(ρ T) = Re tr(ρ T)`. -/
theorem trace_mul_chsh_real {ρ A₀ A₁ B₀ B₁ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    (((ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace.re : ℝ) : ℂ)
      = (ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace :=
  trace_mul_eq_re (Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian) h.chsh_isSelfAdjoint

/-- **S4: the Bell correlation of any state is at most `√2`** (the Summers–Werner
normalization `(1/2)·|⟨T⟩|`, as in PSI's `bellCorrelation_le_sqrt_two`), for every CHSH
contraction tuple — via S3 and the expectation bound. -/
theorem bell_correlation_le_sqrt_two {ρ A₀ A₁ B₀ B₁ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    (1 / 2 : ℝ) * |(ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace.re| ≤ Real.sqrt 2 := by
  have h1 := abs_re_trace_mul_le_norm hρ.posSemidef hρ.trace_eq_one h.chsh_isSelfAdjoint
  have h2 := chsh_norm_le_of_contractions h
  linarith

/-- **S4′: the classical bound for states.**  If either party commutes, the Bell
correlation of any state is at most `1`. -/
theorem bell_correlation_le_one_of_comm {ρ A₀ A₁ B₀ B₁ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    (1 / 2 : ℝ) * |(ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace.re| ≤ 1 := by
  have h1 := abs_re_trace_mul_le_norm hρ.posSemidef hρ.trace_eq_one h.chsh_isSelfAdjoint
  have h2 := chsh_norm_le_two_of_contractions_of_comm h hcomm
  linarith

/-- Necessity for states: a Bell correlation above `1` in any state forces both parties
noncommuting. -/
theorem noncomm_of_bell_correlation_gt_one {ρ A₀ A₁ B₀ B₁ : Matrix n n ℂ}
    (hρ : IsDensityMatrix ρ) (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hgt : 1 < (1 / 2 : ℝ) * |(ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace.re|) :
    A₀ * A₁ ≠ A₁ * A₀ ∧ B₀ * B₁ ≠ B₁ * B₀ := by
  refine noncomm_of_chsh_norm_gt_two_of_contractions h ?_
  have h1 := abs_re_trace_mul_le_norm hρ.posSemidef hρ.trace_eq_one h.chsh_isSelfAdjoint
  linarith

end TsirelsonContractions
