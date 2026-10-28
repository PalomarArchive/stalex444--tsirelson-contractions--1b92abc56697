module

public import Mathlib
public import TsirelsonContractions.Parallelogram
public import TsirelsonContractions.Dilation

@[expose] public section

/-!
# S3 — The transfer: exact CHSH constants from involutions to contractions

Let `A₀ A₁ B₀ B₁` be self-adjoint contractions (`n × n` complex matrices, ℓ²-operator norm)
with the four cross-party commutations — an `IsCHSHContractionTuple`.  Dilating each on
its own ancilla (`dil₁ … dil₄`, file `Dilation.lean`) produces a genuine Mathlib
`IsCHSHTuple` of self-adjoint involutions on `Dil4 n`, whose CHSH operator `T̃`
compresses to the original `T` and satisfies `‖T‖ ≤ ‖T̃‖`.  Hence every norm bound
proved for involutions (the author's exact-constant suite, PALOMAR-2026-08-19-000007) transfers
verbatim:

* `chsh_norm_le_of_contractions` — `‖T‖ ≤ 2√2` (Tsirelson), by the involution route;
* `chsh_norm_le_two_of_contractions_of_comm` — `‖T‖ ≤ 2` if either party commutes;
* `noncomm_of_chsh_norm_gt_two_of_contractions` — `2 < ‖T‖` forces both parties
  noncommuting.

For comparison, `chsh_norm_le_of_norm_le_one` is the matrix instance of the
parallelogram bound S1 (no self-adjointness, no commutation), obtained by transporting
along `Matrix.toEuclideanCLM`; the two routes agree on the constant `2√2`.

The transfer was written for this package (2026-10-27), relative to PALOMAR-2026-08-19-000007
and to the parallelogram bound; no proof of the contraction case by this route was found in the
sources surveyed (sweep of 2026-10-27/28: Mathlib at the pin, PSI oqp-batch-2026, Isabelle/AFP,
CoqQ, physlib, Lean-QuantumInfo, openai/math, QuAIR/Lean-QIT, vidick/MIPRE-formalization, and a
GitHub-wide code search for `IsCHSHTuple`, `Tsirelson`, `CHSH` in Lean, Coq and Isabelle on
2026-10-28); the compression-norm lemma is standard.
-/

namespace TsirelsonContractions

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A **CHSH contraction tuple**: four self-adjoint contractions with the four cross-party
commutations.  Mirrors Mathlib's `IsCHSHTuple` with `A² = 1` relaxed to `‖A‖ ≤ 1`. -/
structure IsCHSHContractionTuple (A₀ A₁ B₀ B₁ : Matrix n n ℂ) : Prop where
  A₀_sa : IsSelfAdjoint A₀
  A₁_sa : IsSelfAdjoint A₁
  B₀_sa : IsSelfAdjoint B₀
  B₁_sa : IsSelfAdjoint B₁
  A₀_norm : ‖A₀‖ ≤ 1
  A₁_norm : ‖A₁‖ ≤ 1
  B₀_norm : ‖B₀‖ ≤ 1
  B₁_norm : ‖B₁‖ ≤ 1
  A₀B₀_commutes : A₀ * B₀ = B₀ * A₀
  A₀B₁_commutes : A₀ * B₁ = B₁ * A₀
  A₁B₀_commutes : A₁ * B₀ = B₀ * A₁
  A₁B₁_commutes : A₁ * B₁ = B₁ * A₁

/-- Every CHSH tuple of matrices (self-adjoint involutions) is a CHSH contraction tuple:
a self-adjoint involution has norm `≤ 1`. -/
theorem isCHSHContractionTuple_of_isCHSHTuple {A₀ A₁ B₀ B₁ : Matrix n n ℂ}
    (h : IsCHSHTuple A₀ A₁ B₀ B₁) : IsCHSHContractionTuple A₀ A₁ B₀ B₁ where
  A₀_sa := h.A₀_sa
  A₁_sa := h.A₁_sa
  B₀_sa := h.B₀_sa
  B₁_sa := h.B₁_sa
  A₀_norm := norm_le_one_of_selfAdjoint_involution h.A₀_sa h.A₀_inv
  A₁_norm := norm_le_one_of_selfAdjoint_involution h.A₁_sa h.A₁_inv
  B₀_norm := norm_le_one_of_selfAdjoint_involution h.B₀_sa h.B₀_inv
  B₁_norm := norm_le_one_of_selfAdjoint_involution h.B₁_sa h.B₁_inv
  A₀B₀_commutes := h.A₀B₀_commutes
  A₀B₁_commutes := h.A₀B₁_commutes
  A₁B₀_commutes := h.A₁B₀_commutes
  A₁B₁_commutes := h.A₁B₁_commutes

/-- Cross-commutation makes the CHSH operator of a contraction tuple self-adjoint
(same proof as `chsh_sa`; the involution relations are not used). -/
theorem IsCHSHContractionTuple.chsh_isSelfAdjoint {A₀ A₁ B₀ B₁ : Matrix n n ℂ}
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    IsSelfAdjoint (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) := by
  show star _ = _
  rw [star_sub, star_add, star_add, star_mul, star_mul, star_mul, star_mul,
    h.A₀_sa.star_eq, h.A₁_sa.star_eq, h.B₀_sa.star_eq, h.B₁_sa.star_eq,
    ← h.A₀B₀_commutes, ← h.A₀B₁_commutes, ← h.A₁B₀_commutes, ← h.A₁B₁_commutes]

/-! ## (a) The dilated quadruple is a CHSH tuple -/

/-- **S3(a).**  The four-ancilla dilations of a CHSH contraction tuple form a Mathlib
`IsCHSHTuple` (self-adjoint involutions, cross-party commuting). -/
theorem IsCHSHContractionTuple.dil {A₀ A₁ B₀ B₁ : Matrix n n ℂ}
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    IsCHSHTuple (dil₁ A₀) (dil₂ A₁) (dil₃ B₀) (dil₄ B₁) where
  A₀_inv := by rw [sq, dil₁_mul_self h.A₀_sa h.A₀_norm]
  A₁_inv := by rw [sq, dil₂_mul_self h.A₁_sa h.A₁_norm]
  B₀_inv := by rw [sq, dil₃_mul_self h.B₀_sa h.B₀_norm]
  B₁_inv := by rw [sq, dil₄_mul_self h.B₁_sa h.B₁_norm]
  A₀_sa := dil₁_conjTranspose h.A₀_sa h.A₀_norm
  A₁_sa := dil₂_conjTranspose h.A₁_sa h.A₁_norm
  B₀_sa := dil₃_conjTranspose h.B₀_sa h.B₀_norm
  B₁_sa := dil₄_conjTranspose h.B₁_sa h.B₁_norm
  A₀B₀_commutes := (dil₁_commute_dil₃ h.A₀B₀_commutes).eq
  A₀B₁_commutes := (dil₁_commute_dil₄ h.A₀B₁_commutes).eq
  A₁B₀_commutes := (dil₂_commute_dil₃ h.A₁B₀_commutes).eq
  A₁B₁_commutes := (dil₂_commute_dil₄ h.A₁B₁_commutes).eq

/-! ## (b) Compression and the transfer inequality -/

/-- The dilated CHSH operator compresses to the original one. -/
theorem compress4_chsh (A₀ A₁ B₀ B₁ : Matrix n n ℂ) :
    compress4 (dil₁ A₀ * dil₃ B₀ + dil₁ A₀ * dil₄ B₁ + dil₂ A₁ * dil₃ B₀ - dil₂ A₁ * dil₄ B₁)
      = A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ := by
  rw [compress4_sub, compress4_add, compress4_add, compress4_dil₁_mul_dil₃,
    compress4_dil₁_mul_dil₄, compress4_dil₂_mul_dil₃, compress4_dil₂_mul_dil₄]

/-- **S3(b): the transfer inequality** `‖T‖ ≤ ‖T̃‖` — compression does not increase the
ℓ²-operator norm.  No hypothesis on the four matrices is needed. -/
theorem chsh_norm_le_chsh_dil_norm (A₀ A₁ B₀ B₁ : Matrix n n ℂ) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖
      ≤ ‖dil₁ A₀ * dil₃ B₀ + dil₁ A₀ * dil₄ B₁ + dil₂ A₁ * dil₃ B₀ - dil₂ A₁ * dil₄ B₁‖ := by
  rw [← compress4_chsh]; exact l2_opNorm_compress4_le _

/-! ## (c) Tsirelson and the classical bound for contractions -/

/-- **S3(c): Tsirelson's bound for contractions, by the involution route.**  For a CHSH
contraction tuple, `‖T‖ ≤ 2√2`.  (`chsh_norm_le` applied to the dilations, then
compressed.) -/
theorem chsh_norm_le_of_contractions {A₀ A₁ B₀ B₁ : Matrix n n ℂ}
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 * Real.sqrt 2 :=
  (chsh_norm_le_chsh_dil_norm A₀ A₁ B₀ B₁).trans (chsh_norm_le h.dil)

/-- **S3(c′): the classical bound for contractions.**  If either party's pair commutes,
`‖T‖ ≤ 2` — the contraction form of `chsh_norm_of_comm` (PALOMAR-2026-08-19-000007).  Requires one
ancilla per observable, so that intra-party commutation transfers to the dilations. -/
theorem chsh_norm_le_two_of_contractions_of_comm {A₀ A₁ B₀ B₁ : Matrix n n ℂ}
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 := by
  refine (chsh_norm_le_chsh_dil_norm A₀ A₁ B₀ B₁).trans (chsh_norm_le_two_of_comm h.dil ?_)
  rcases hcomm with hA | hB
  · exact Or.inl (dil₁_commute_dil₂ hA).eq
  · exact Or.inr (dil₃_commute_dil₄ hB).eq

/-! ## (d) Necessity of noncommutativity for contractions -/

/-- **S3(d).**  Any CHSH contraction tuple with `‖T‖ > 2` is noncommuting in **both**
parties (contraction form of `noncomm_of_chsh_norm_gt_two`). -/
theorem noncomm_of_chsh_norm_gt_two_of_contractions {A₀ A₁ B₀ B₁ : Matrix n n ℂ}
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hgt : 2 < ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖) :
    A₀ * A₁ ≠ A₁ * A₀ ∧ B₀ * B₁ ≠ B₁ * B₀ := by
  constructor
  · intro hA
    exact absurd (chsh_norm_le_two_of_contractions_of_comm h (Or.inl hA)) (not_le.mpr hgt)
  · intro hB
    exact absurd (chsh_norm_le_two_of_contractions_of_comm h (Or.inr hB)) (not_le.mpr hgt)

/-! ## The parallelogram route, for comparison (matrix instance of S1) -/

/-- **S1 for matrices** (folklore / PSI 2026): four matrices of ℓ²-operator norm `≤ 1`, with
no self-adjointness and no commutation, have CHSH operator norm `≤ 2√2`.  Obtained by
transporting `chsh_norm_le_two_sqrt_two_of_contractions'` along `Matrix.toEuclideanCLM`. -/
theorem chsh_norm_le_of_norm_le_one (A₀ A₁ B₀ B₁ : Matrix n n ℂ)
    (hA₀ : ‖A₀‖ ≤ 1) (hA₁ : ‖A₁‖ ≤ 1) (hB₀ : ‖B₀‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 * Real.sqrt 2 := by
  rw [Matrix.cstar_norm_def, map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
  exact chsh_norm_le_two_sqrt_two_of_contractions' _ _ _ _ hA₀ hA₁ hB₀ hB₁

end TsirelsonContractions
