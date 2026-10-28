module
public import Mathlib

@[expose] public section
/-!
# Audit of the imported definitions

The compared statements in `Challenge.lean` rest on definitions imported from Mathlib (pinned
revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`): the ℓ²-operator norm on `Matrix n n ℂ`
(the scoped instances of `Matrix.Norms.L2Operator`, transported from the operator norm on
`EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n` through `Matrix.toEuclideanCLM`); the predicate
`IsSelfAdjoint` (`star x = x`; on matrices `star` is the conjugate transpose, on `E →L[ℂ] E` the
adjoint `ContinuousLinearMap.adjoint`); positive semidefiniteness `Matrix.PosSemidef` and the
scoped partial order `ComplexOrder` on `ℂ`, with the Loewner order `MatrixOrder` on matrices; the
trace `Matrix.trace`; the operator norm on `E →L[ℂ] E`; the Hilbert sum `WithLp 2 (E × E)` on
which the Hilbert-space proofs dilate; and Mathlib's `IsCHSHTuple`, which the contraction tuples
of this entry mirror. Their pinned source text is quoted verbatim, with permalinks, in
`MATHLIB_DEFINITIONS.md`. This file imports Mathlib only and is not part of the compared set. It
records, as kernel-checked theorems, the facts about those definitions that the informal account
relies on, so that the correspondence can be audited from this repository alone:

* `matrix_norm_eq_toEuclideanCLM` — under `open scoped Matrix.Norms.L2Operator`, `‖A‖` is the
  operator norm of the continuous linear map `Matrix.toEuclideanCLM A` on `EuclideanSpace ℂ n`
  (`rfl`). This is the norm in statements 1–5.
* `matrix_norm_le_one_iff` — `‖A‖ ≤ 1` means exactly that `toEuclideanCLM A` is a contraction:
  `‖toEuclideanCLM A x‖ ≤ ‖x‖` for every `x`. This is the hypothesis `‖Aᵢ‖ ≤ 1` of the matrix
  contraction tuples.
* `euclideanSpace_norm_eq` — the norm on `EuclideanSpace ℂ n` is the ℓ² norm of the coordinates.
* `matrix_norm_conjTranspose_mul_self` — the C*-identity `‖Aᴴ * A‖ = ‖A‖ * ‖A‖` for this norm.
* `isSelfAdjoint_iff_star_eq`, `matrix_isSelfAdjoint_iff_conjTranspose`,
  `matrix_isHermitian_iff_isSelfAdjoint` — `IsSelfAdjoint x` is `star x = x`; on matrices this is
  `Aᴴ = A`, i.e. `A` is Hermitian.
* `posSemidef_iff` — `Matrix.PosSemidef M` unfolds to: `M` Hermitian and `xᴴ M x ≥ 0` for every
  finitely supported `x`; `posSemidef_isHermitian` — a positive semidefinite matrix is Hermitian.
* `posSemidef_iff_nonneg` — under the scoped Loewner order `MatrixOrder`
  (`A ≤ B ↔ (B - A).PosSemidef`), `M.PosSemidef ↔ 0 ≤ M`.
* `complex_le_def`, `complex_nonneg_iff` — the scoped order `ComplexOrder`:
  `z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im`, so `0 ≤ z ↔ 0 ≤ z.re ∧ 0 = z.im`. This is the order under
  which `IsDensityMatrix` reads `Matrix.PosSemidef`.
* `trace_eq_sum_diag` — `Matrix.trace A = ∑ i, A i i` (`rfl`); the trace of statements 4–5.
* `clm_norm_def`, `clm_le_opNorm`, `clm_norm_le_one_iff` — the operator norm on `E →L[ℂ] E` is
  the infimum of the bounds `c` with `‖A x‖ ≤ c * ‖x‖`; `‖A x‖ ≤ ‖A‖ * ‖x‖`; `‖A‖ ≤ 1` iff `A` is
  a contraction. This is the norm and the hypothesis `‖Aᵢ‖ ≤ 1` in statements 6–9.
* `clm_star_eq_adjoint`, `clm_isSelfAdjoint_iff_adjoint_eq`, `clm_adjoint_inner_left` — on
  `E →L[ℂ] E` (`E` complete) the star operation is the adjoint, so `IsSelfAdjoint A ↔ A† = A`,
  and `⟪A† x, y⟫ = ⟪x, A y⟫`. This is the self-adjointness in statements 6–8.
* `withLp_norm_sq`, `withLp_norm_inl`, `withLp_inner` — the Hilbert sum `WithLp 2 (E × F)` carries
  the ℓ² norm `‖x‖² = ‖x.fst‖² + ‖x.snd‖²`, the first summand sits in it isometrically
  (`‖toLp 2 (x, 0)‖ = ‖x‖`), and the inner product is the sum of the componentwise inner
  products. This is the space on which the Hilbert-space dilation lives (not part of any compared
  statement).
* `isCHSHTuple_iff` — Mathlib's `IsCHSHTuple A₀ A₁ B₀ B₁` is exactly: four involutions, four
  self-adjointness conditions, four cross-party commutations. A CHSH contraction tuple of this
  entry keeps the last two groups and relaxes the involution relations to `‖Aᵢ‖ ≤ 1`, `‖Bⱼ‖ ≤ 1`.

Each theorem is a restatement of the named Mathlib declaration or a `rfl`/`Iff.rfl`; none uses
anything from this entry.
-/

namespace DefinitionAudit

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

section MatrixNorm

variable {n : Type*} [Fintype n]

/-- The norm on `EuclideanSpace ℂ n` is the ℓ² norm of the coordinates (Mathlib's
`EuclideanSpace.norm_eq`). -/
theorem euclideanSpace_norm_eq (x : EuclideanSpace ℂ n) : ‖x‖ = √(∑ i, ‖x i‖ ^ 2) :=
  EuclideanSpace.norm_eq x

variable [DecidableEq n]

/-- Under the scoped instances of `Matrix.Norms.L2Operator`, the norm of a square matrix is the
operator norm of the continuous linear map `Matrix.toEuclideanCLM A` on `EuclideanSpace ℂ n`
(Mathlib's `Matrix.cstar_norm_def`; `rfl`). -/
theorem matrix_norm_eq_toEuclideanCLM (A : Matrix n n ℂ) :
    ‖A‖ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ :=
  Matrix.cstar_norm_def A

/-- `‖A‖ ≤ 1` means exactly that `toEuclideanCLM A` is a contraction on `EuclideanSpace ℂ n`
(`Matrix.cstar_norm_def` with `ContinuousLinearMap.opNorm_le_iff`). -/
theorem matrix_norm_le_one_iff (A : Matrix n n ℂ) :
    ‖A‖ ≤ 1 ↔ ∀ x : EuclideanSpace ℂ n, ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ ≤ ‖x‖ := by
  rw [Matrix.cstar_norm_def, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  simp only [one_mul]

/-- The C*-identity for the ℓ²-operator norm (Mathlib's
`Matrix.l2_opNorm_conjTranspose_mul_self`). -/
theorem matrix_norm_conjTranspose_mul_self (A : Matrix n n ℂ) : ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ :=
  Matrix.l2_opNorm_conjTranspose_mul_self A

end MatrixNorm

section SelfAdjointAndOrder

/-- `IsSelfAdjoint x` unfolds to `star x = x` (Mathlib's definition; `Iff.rfl`). -/
theorem isSelfAdjoint_iff_star_eq {R : Type*} [Star R] (x : R) : IsSelfAdjoint x ↔ star x = x :=
  Iff.rfl

/-- On matrices `star` is the conjugate transpose (Mathlib's `Matrix.star_eq_conjTranspose`), so
`IsSelfAdjoint A ↔ Aᴴ = A`. -/
theorem matrix_isSelfAdjoint_iff_conjTranspose {n : Type*} (A : Matrix n n ℂ) :
    IsSelfAdjoint A ↔ Aᴴ = A :=
  Matrix.isHermitian_iff_isSelfAdjoint.symm

/-- A matrix is Hermitian iff it is self-adjoint (Mathlib's `Matrix.isHermitian_iff_isSelfAdjoint`;
`Iff.rfl`). -/
theorem matrix_isHermitian_iff_isSelfAdjoint {n : Type*} (A : Matrix n n ℂ) :
    A.IsHermitian ↔ IsSelfAdjoint A :=
  Matrix.isHermitian_iff_isSelfAdjoint

/-- `Matrix.PosSemidef M` unfolds to: `M` is Hermitian and `xᴴ M x` is nonnegative (in the scoped
order `ComplexOrder`) for every finitely supported `x` (Mathlib's definition; `Iff.rfl`). -/
theorem posSemidef_iff {n : Type*} (M : Matrix n n ℂ) :
    M.PosSemidef ↔
      M.IsHermitian ∧ ∀ x : n →₀ ℂ, 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj :=
  Iff.rfl

/-- A positive semidefinite matrix is Hermitian (the first component of `Matrix.PosSemidef`). -/
theorem posSemidef_isHermitian {n : Type*} {M : Matrix n n ℂ} (h : M.PosSemidef) : M.IsHermitian :=
  h.1

/-- Under the scoped Loewner order `MatrixOrder` (`A ≤ B ↔ (B - A).PosSemidef`), positive
semidefiniteness is nonnegativity (Mathlib's `Matrix.nonneg_iff_posSemidef`). -/
theorem posSemidef_iff_nonneg {n : Type*} (M : Matrix n n ℂ) : M.PosSemidef ↔ 0 ≤ M :=
  Matrix.nonneg_iff_posSemidef.symm

/-- The scoped order `ComplexOrder` on `ℂ` (Mathlib's `Complex.le_def`; `Iff.rfl`). -/
theorem complex_le_def (z w : ℂ) : z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im :=
  Complex.le_def

/-- Nonnegativity in the scoped order `ComplexOrder` (Mathlib's `Complex.nonneg_iff`). -/
theorem complex_nonneg_iff (z : ℂ) : 0 ≤ z ↔ 0 ≤ z.re ∧ 0 = z.im :=
  Complex.nonneg_iff

/-- The trace is the sum of the diagonal entries (Mathlib's `Matrix.trace`; `rfl`). -/
theorem trace_eq_sum_diag {n : Type*} [Fintype n] (A : Matrix n n ℂ) : A.trace = ∑ i, A i i :=
  rfl

end SelfAdjointAndOrder

section OperatorNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The operator norm on `E →L[ℂ] E` is the infimum of the bounds (Mathlib's
`ContinuousLinearMap.norm_def`; `rfl`). -/
theorem clm_norm_def (A : E →L[ℂ] E) : ‖A‖ = sInf {c | 0 ≤ c ∧ ∀ x, ‖A x‖ ≤ c * ‖x‖} :=
  rfl

/-- The fundamental property of the operator norm (Mathlib's `ContinuousLinearMap.le_opNorm`). -/
theorem clm_le_opNorm (A : E →L[ℂ] E) (x : E) : ‖A x‖ ≤ ‖A‖ * ‖x‖ :=
  A.le_opNorm x

/-- `‖A‖ ≤ 1` iff `A` is a contraction (Mathlib's `ContinuousLinearMap.opNorm_le_iff`). -/
theorem clm_norm_le_one_iff (A : E →L[ℂ] E) : ‖A‖ ≤ 1 ↔ ∀ x, ‖A x‖ ≤ ‖x‖ := by
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  simp only [one_mul]

end OperatorNorm

section Adjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On `E →L[ℂ] E` (`E` complete) the star operation is the adjoint (Mathlib's
`ContinuousLinearMap.star_eq_adjoint`; `rfl`). -/
theorem clm_star_eq_adjoint (A : E →L[ℂ] E) : star A = ContinuousLinearMap.adjoint A :=
  rfl

/-- A bounded operator is self-adjoint iff it equals its adjoint (Mathlib's
`ContinuousLinearMap.isSelfAdjoint_iff'`). -/
theorem clm_isSelfAdjoint_iff_adjoint_eq (A : E →L[ℂ] E) :
    IsSelfAdjoint A ↔ ContinuousLinearMap.adjoint A = A :=
  ContinuousLinearMap.isSelfAdjoint_iff'

/-- The defining property of the adjoint (Mathlib's `ContinuousLinearMap.adjoint_inner_left`). -/
theorem clm_adjoint_inner_left (A : E →L[ℂ] E) (x y : E) :
    ⟪ContinuousLinearMap.adjoint A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left A y x

end Adjoint

section HilbertSum

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- `WithLp 2 (E × F)` carries the ℓ² norm (Mathlib's `WithLp.prod_norm_sq_eq_of_L2`). -/
theorem withLp_norm_sq (x : WithLp 2 (E × F)) : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 x

/-- The first summand sits isometrically in the Hilbert sum: `‖toLp 2 (x, 0)‖ = ‖x‖`. -/
theorem withLp_norm_inl (x : E) : ‖(WithLp.toLp 2 (x, (0 : F)) : WithLp 2 (E × F))‖ = ‖x‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.sqrt_sq (norm_nonneg x)]

variable [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]

/-- The inner product on `WithLp 2 (E × F)` is the sum of the componentwise inner products
(Mathlib's `WithLp.prod_inner_apply`; `rfl`). -/
theorem withLp_inner (x y : WithLp 2 (E × F)) :
    ⟪x, y⟫_ℂ = ⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, y.snd⟫_ℂ :=
  rfl

end HilbertSum

section CHSH

/-- Mathlib's `IsCHSHTuple A₀ A₁ B₀ B₁` is exactly: four involutions, four self-adjointness
conditions, and the four cross-party commutations. The contraction tuples of this entry keep the
second and third groups and relax the first to `‖Aᵢ‖ ≤ 1`, `‖Bⱼ‖ ≤ 1`. -/
theorem isCHSHTuple_iff {R : Type*} [Monoid R] [StarMul R] (A₀ A₁ B₀ B₁ : R) :
    IsCHSHTuple A₀ A₁ B₀ B₁ ↔
      (A₀ ^ 2 = 1 ∧ A₁ ^ 2 = 1 ∧ B₀ ^ 2 = 1 ∧ B₁ ^ 2 = 1) ∧
      (IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁) ∧
      (A₀ * B₀ = B₀ * A₀ ∧ A₀ * B₁ = B₁ * A₀ ∧ A₁ * B₀ = B₀ * A₁ ∧ A₁ * B₁ = B₁ * A₁) :=
  ⟨fun h => ⟨⟨h.A₀_inv, h.A₁_inv, h.B₀_inv, h.B₁_inv⟩, ⟨h.A₀_sa, h.A₁_sa, h.B₀_sa, h.B₁_sa⟩,
      ⟨h.A₀B₀_commutes, h.A₀B₁_commutes, h.A₁B₀_commutes, h.A₁B₁_commutes⟩⟩,
   fun ⟨⟨h₁, h₂, h₃, h₄⟩, ⟨h₅, h₆, h₇, h₈⟩, ⟨h₉, h₁₀, h₁₁, h₁₂⟩⟩ =>
      ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩⟩

end CHSH

end DefinitionAudit

-- Axiom audit of this file: every declaration must depend on at most
-- {propext, Classical.choice, Quot.sound}.
#print axioms DefinitionAudit.matrix_norm_eq_toEuclideanCLM
#print axioms DefinitionAudit.matrix_norm_le_one_iff
#print axioms DefinitionAudit.euclideanSpace_norm_eq
#print axioms DefinitionAudit.matrix_norm_conjTranspose_mul_self
#print axioms DefinitionAudit.isSelfAdjoint_iff_star_eq
#print axioms DefinitionAudit.matrix_isSelfAdjoint_iff_conjTranspose
#print axioms DefinitionAudit.matrix_isHermitian_iff_isSelfAdjoint
#print axioms DefinitionAudit.posSemidef_iff
#print axioms DefinitionAudit.posSemidef_isHermitian
#print axioms DefinitionAudit.posSemidef_iff_nonneg
#print axioms DefinitionAudit.complex_le_def
#print axioms DefinitionAudit.complex_nonneg_iff
#print axioms DefinitionAudit.trace_eq_sum_diag
#print axioms DefinitionAudit.clm_norm_def
#print axioms DefinitionAudit.clm_le_opNorm
#print axioms DefinitionAudit.clm_norm_le_one_iff
#print axioms DefinitionAudit.clm_star_eq_adjoint
#print axioms DefinitionAudit.clm_isSelfAdjoint_iff_adjoint_eq
#print axioms DefinitionAudit.clm_adjoint_inner_left
#print axioms DefinitionAudit.withLp_norm_sq
#print axioms DefinitionAudit.withLp_norm_inl
#print axioms DefinitionAudit.withLp_inner
#print axioms DefinitionAudit.isCHSHTuple_iff
