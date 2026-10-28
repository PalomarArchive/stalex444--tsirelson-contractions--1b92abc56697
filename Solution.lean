module

public import Mathlib
public import TsirelsonContractions

public section

/-!
# Proofs of the statements in `Challenge.lean`

Each theorem below has exactly the statement of its counterpart in `Challenge.lean` and is
proved by the corresponding theorem of the library `TsirelsonContractions`:

* statements 1–3 (matrices): `TsirelsonContractions.chsh_norm_le_of_contractions`,
  `chsh_norm_le_two_of_contractions_of_comm`, `noncomm_of_chsh_norm_gt_two_of_contractions`
  (`TsirelsonContractions/Transfer.lean`);
* statements 4–5 (states): `bell_correlation_le_sqrt_two`, `bell_correlation_le_one_of_comm`
  (`TsirelsonContractions/State.lean`);
* statements 6–8 (bounded operators): `TsirelsonContractions.Hilbert.chsh_norm_le_of_contractions`,
  `Hilbert.chsh_norm_le_two_of_contractions_of_comm`,
  `Hilbert.noncomm_of_chsh_norm_gt_two_of_contractions`
  (`TsirelsonContractions/HilbertDilation.lean`);
* statement 9 (the parallelogram bound): `chsh_norm_le_two_sqrt_two_of_contractions`
  (`TsirelsonContractions/Parallelogram.lean`).

The structures `IsCHSHContractionTuple`, `IsDensityMatrix` and `Hilbert.IsCHSHContractionTuple`
in the statements are the library's; `Challenge.lean` carries verbatim copies under the same
names, so the statements agree constant for constant.
-/

namespace TsirelsonContractions.Entry

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem chsh_norm_le_of_contractions {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ A₁ B₀ B₁ : Matrix n n ℂ} (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 * Real.sqrt 2 :=
  TsirelsonContractions.chsh_norm_le_of_contractions h

theorem chsh_norm_le_two_of_contractions_of_comm {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ A₁ B₀ B₁ : Matrix n n ℂ} (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 :=
  TsirelsonContractions.chsh_norm_le_two_of_contractions_of_comm h hcomm

theorem noncomm_of_chsh_norm_gt_two_of_contractions {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ A₁ B₀ B₁ : Matrix n n ℂ} (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hgt : 2 < ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖) :
    A₀ * A₁ ≠ A₁ * A₀ ∧ B₀ * B₁ ≠ B₁ * B₀ :=
  TsirelsonContractions.noncomm_of_chsh_norm_gt_two_of_contractions h hgt

theorem bell_correlation_le_sqrt_two {n : Type*} [Fintype n] [DecidableEq n]
    {ρ A₀ A₁ B₀ B₁ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    (1 / 2 : ℝ) * |(ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace.re| ≤ Real.sqrt 2 :=
  TsirelsonContractions.bell_correlation_le_sqrt_two hρ h

theorem bell_correlation_le_one_of_comm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ A₀ A₁ B₀ B₁ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    (1 / 2 : ℝ) * |(ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace.re| ≤ 1 :=
  TsirelsonContractions.bell_correlation_le_one_of_comm hρ h hcomm

namespace Hilbert

theorem chsh_norm_le_of_contractions {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : TsirelsonContractions.Hilbert.IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 * Real.sqrt 2 :=
  TsirelsonContractions.Hilbert.chsh_norm_le_of_contractions h

theorem chsh_norm_le_two_of_contractions_of_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : TsirelsonContractions.Hilbert.IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 :=
  TsirelsonContractions.Hilbert.chsh_norm_le_two_of_contractions_of_comm h hcomm

theorem noncomm_of_chsh_norm_gt_two_of_contractions {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : TsirelsonContractions.Hilbert.IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hgt : 2 < ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖) :
    A₀ * A₁ ≠ A₁ * A₀ ∧ B₀ * B₁ ≠ B₁ * B₀ :=
  TsirelsonContractions.Hilbert.noncomm_of_chsh_norm_gt_two_of_contractions h hgt

end Hilbert

theorem chsh_norm_le_two_sqrt_two_of_contractions {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A₀ A₁ B₀ B₁ : H →L[ℂ] H)
    (hA₀ : ‖A₀‖ ≤ 1) (hA₁ : ‖A₁‖ ≤ 1) (hB₀ : ‖B₀‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) :
    ‖A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)‖ ≤ 2 * Real.sqrt 2 :=
  TsirelsonContractions.chsh_norm_le_two_sqrt_two_of_contractions A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁

end TsirelsonContractions.Entry

/-! ### Axiom audit of the compared theorems (printed on every build) -/

#print axioms TsirelsonContractions.Entry.chsh_norm_le_of_contractions
#print axioms TsirelsonContractions.Entry.chsh_norm_le_two_of_contractions_of_comm
#print axioms TsirelsonContractions.Entry.noncomm_of_chsh_norm_gt_two_of_contractions
#print axioms TsirelsonContractions.Entry.bell_correlation_le_sqrt_two
#print axioms TsirelsonContractions.Entry.bell_correlation_le_one_of_comm
#print axioms TsirelsonContractions.Entry.Hilbert.chsh_norm_le_of_contractions
#print axioms TsirelsonContractions.Entry.Hilbert.chsh_norm_le_two_of_contractions_of_comm
#print axioms TsirelsonContractions.Entry.Hilbert.noncomm_of_chsh_norm_gt_two_of_contractions
#print axioms TsirelsonContractions.Entry.chsh_norm_le_two_sqrt_two_of_contractions
