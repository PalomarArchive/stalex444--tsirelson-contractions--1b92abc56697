module

public import Mathlib

@[expose] public section

/-!
# CHSH bounds for contractions by dilation: Tsirelson's bound, the classical bound under a
commuting party, and the necessity of noncommutativity

This file is the statement of record. It imports only Mathlib. The three definitions it uses —
`IsCHSHContractionTuple` for matrices, `IsDensityMatrix`, and `Hilbert.IsCHSHContractionTuple`
for bounded operators — are copied verbatim (same names, same bodies, same section context)
from the library modules named at the `-- verbatim:` markers below;
`scripts/check_challenge_definitions.py` checks the copies. Comparator checks that
`Solution.lean` proves exactly the nine theorems stated here, using only the axioms `propext`,
`Quot.sound` and `Classical.choice`.

## Setting

Throughout, `T` is the CHSH operator `A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁` of four
observables (Mathlib's `IsCHSHTuple` convention). A *CHSH contraction tuple* is four
self-adjoint operators of norm at most `1` with the four cross-party commutations
`Aᵢ Bⱼ = Bⱼ Aᵢ`: Mathlib's `IsCHSHTuple` with the involution relations `Aᵢ² = 1`, `Bⱼ² = 1`
relaxed to `‖Aᵢ‖ ≤ 1`, `‖Bⱼ‖ ≤ 1`. Matrices `Matrix n n ℂ` (`n` a finite type with decidable
equality) carry the ℓ²-operator norm (`open scoped Matrix.Norms.L2Operator`); bounded operators
`E →L[ℂ] E` on a complete complex inner-product space carry the operator norm.

## The nine statements

Matrices, namespace `TsirelsonContractions.Entry`:

1. `chsh_norm_le_of_contractions` — `‖T‖ ≤ 2√2` for every CHSH contraction tuple.
2. `chsh_norm_le_two_of_contractions_of_comm` — `‖T‖ ≤ 2` if `A₀ A₁ = A₁ A₀` or
   `B₀ B₁ = B₁ B₀`.
3. `noncomm_of_chsh_norm_gt_two_of_contractions` — `2 < ‖T‖` forces `A₀ A₁ ≠ A₁ A₀` and
   `B₀ B₁ ≠ B₁ B₀`.
4. `bell_correlation_le_sqrt_two` — for every density matrix `ρ`, `(1/2)·|Re tr(ρ T)| ≤ √2`.
5. `bell_correlation_le_one_of_comm` — `(1/2)·|Re tr(ρ T)| ≤ 1` if either party commutes.

Bounded operators on a complete complex inner-product space, namespace
`TsirelsonContractions.Entry.Hilbert`:

6. `Hilbert.chsh_norm_le_of_contractions` — `‖T‖ ≤ 2√2` for every CHSH contraction tuple.
7. `Hilbert.chsh_norm_le_two_of_contractions_of_comm` — `‖T‖ ≤ 2` if either party commutes.
8. `Hilbert.noncomm_of_chsh_norm_gt_two_of_contractions` — `2 < ‖T‖` forces both parties
   noncommuting.

Contractions with no self-adjointness and no commutation, on any complex inner-product space
(completeness not needed):

9. `chsh_norm_le_two_sqrt_two_of_contractions` — `‖A₀ (B₀ + B₁) + A₁ (B₀ − B₁)‖ ≤ 2√2`.

## Attribution

* Statement 9 is restated. The bound is folklore: the parallelogram law applied to `B₀ x`,
  `B₁ x`, then `(a + b)² ≤ 2(a² + b²)`. It was formalized in Lean by Physical Superintelligence
  (`VacuumBellSeparation.norm_chshOp_le_two_sqrt_two`, 2026-10-23, Apache-2.0); the proof in
  this package is written independently and no code is copied.
* The involution-level constants that the proofs of statements 1–3 and 6–8 rest on —
  `‖T‖ ≤ 2√2`, `‖T‖ = 2` under a commuting party (the equality in a nontrivial real C*-normed
  algebra; the `≤` forms in every C*-normed ring), and `‖T‖ > 2` forcing both parties
  noncommuting, for Mathlib's `IsCHSHTuple` — are the author's registered entry
  PALOMAR-2026-08-19-000007 (github.com/stalex444/pdt-lean, branch `norm-entry`, library
  `PdtTsirelsonExact.lean`, namespace `PDT`; registered compared names
  `TsirelsonTightness.chsh_norm_le`, `chsh_norm_of_comm`, `noncomm_of_chsh_norm_gt_two`; v1
  commit `22b7d810`, v2 commit `0dae307f`). They are re-proved in this package as library
  support (`TsirelsonContractions/Involutions.lean`) and are not compared here. The involution
  case for complex matrices is also machine-checked in Isabelle/HOL (Echenim, Mhalla and Mori,
  Archive of Formal Proofs entry `TsirelsonBound`, 2023; its hypothesis `CHSH_cond` requires
  `A0 * A0 = 1`, so it does not cover contractions; sign convention
  `A0 B1 − A0 B0 + A1 B0 + A1 B1`, hypothesis `0 < n`).
* New in this entry: the transfer of those constants from involutions to contractions
  (statements 1–3 for matrices, 6–8 for bounded operators) and the state corollary
  (statements 4–5) — statement 4 relative to Lean-QIT's Kronecker-form state bound (see
  statement 4) and PSI's Hilbert-space state bound; statements 1 and 6 are, as statements, the
  self-adjoint cross-commuting case of statement 9, and their novelty is the proof route. For
  the state-level bound `√2` on a Hilbert space, Physical Superintelligence's
  `chshValue_le_sqrt_two` (per quartet) and `bellCorrelation_le_sqrt_two` (the supremum)
  (commuting von Neumann algebras, from the parallelogram bound, 2026-10-23) are prior art in
  Lean; statement 4 is the matrix form by the dilation route. The route is the Halmos dilation
  `A ↦ A ⊗ Z + √(1 − A²) ⊗ X`
  (Halmos 1950) with one ancilla per observable: the four dilations form a Mathlib
  `IsCHSHTuple` on `n ⊗ (ℂ²)⊗⁴`, every commutation relation among the four observables
  transfers to the dilations, the dilated CHSH operator compresses to `T`, and compression does
  not increase the operator norm. One ancilla per party would not do: for `B₀ = 1`, `B₁ = 0`
  the single-ancilla dilations `1 ⊗ Z` and `1 ⊗ X` anticommute, so the commuting-party bound
  (statements 2, 5, 7) would not transfer. The commutation-preserving one-ancilla-per-measurement
  dilation of POVMs is formalized in Lean in vidick/MIPRE-formalization
  (`CommutingDilation.lean`, 2026-09-29); the involutive dilation of contractions and the
  intra-party transfer are written here. The bounds themselves are classical (Tsirelson 1980
  for `2√2`; the classical bound `2` under a commuting algebra as used by Summers and Werner
  1987); what is new is their derivation from the involution constants by dilation.

## How to read the statements

* `IsCHSHContractionTuple A₀ A₁ B₀ B₁` (matrices) and `Hilbert.IsCHSHContractionTuple`
  (operators) package the twelve hypotheses above as a `Prop`-valued structure.
* `IsDensityMatrix ρ`: `ρ` is positive semidefinite with trace `1` (`Matrix.PosSemidef`
  under the scoped order `ComplexOrder` on `ℂ`).
* The commuting-party hypothesis is the disjunction `A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀`.
* In statements 4–5 the correlation is `(1/2)·|Re tr(ρ T)|`, the Summers–Werner
  normalization (classical bound `1`, Tsirelson bound `√2`). For such `ρ` and `T` the trace
  `tr(ρ T)` is real, so taking the real part loses nothing.
* All bounds are inequalities. For contractions the commuting-party value `2` is an upper
  bound, not an equality (the zero tuple has `T = 0`); the exact value `‖T‖ = 2` is the
  involution statement of PALOMAR-2026-08-19-000007.
-/

/-! ## Definitions, copied verbatim from the library -/

section MatrixDefinitions

namespace TsirelsonContractions

-- verbatim: TsirelsonContractions/Transfer.lean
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
-- end verbatim

end TsirelsonContractions

end MatrixDefinitions

section StateDefinitions

namespace TsirelsonContractions

-- verbatim: TsirelsonContractions/State.lean
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A **density matrix**: positive semidefinite with unit trace. -/
structure IsDensityMatrix (ρ : Matrix n n ℂ) : Prop where
  posSemidef : ρ.PosSemidef
  trace_eq_one : ρ.trace = 1
-- end verbatim

end TsirelsonContractions

end StateDefinitions

section HilbertDefinitions

namespace TsirelsonContractions.Hilbert

open ContinuousLinearMap WithLp
open scoped InnerProductSpace

-- verbatim: TsirelsonContractions/HilbertDilation.lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A CHSH tuple of self-adjoint contractions on a Hilbert space. -/
structure IsCHSHContractionTuple (A₀ A₁ B₀ B₁ : E →L[ℂ] E) : Prop where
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
-- end verbatim

end TsirelsonContractions.Hilbert

end HilbertDefinitions

/-! ## The compared statements -/

namespace TsirelsonContractions.Entry

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- **Tsirelson's bound for contractions (matrices).** For every CHSH contraction tuple of
`n × n` complex matrices — self-adjoint, ℓ²-operator norm at most `1`, cross-party commuting —
the CHSH operator satisfies `‖T‖ ≤ 2√2`. New in this entry as a proof: obtained from the
involution bound of PALOMAR-2026-08-19-000007 by the four-ancilla Halmos dilation and
compression; as a statement, the self-adjoint cross-commuting case of statement 9 (cf. the
library's `chsh_norm_le_of_norm_le_one`). -/
theorem chsh_norm_le_of_contractions {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ A₁ B₀ B₁ : Matrix n n ℂ} (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 * Real.sqrt 2 := by
  sorry

/-- **The classical bound for contractions under a commuting party (matrices).** If, in
addition, `A₀ A₁ = A₁ A₀` or `B₀ B₁ = B₁ B₀`, then `‖T‖ ≤ 2`. New in this entry: the
contraction form of the exact involution constant `‖T‖ = 2` of PALOMAR-2026-08-19-000007;
it needs one ancilla per observable, so that intra-party commutation transfers to the
dilations. -/
theorem chsh_norm_le_two_of_contractions_of_comm {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ A₁ B₀ B₁ : Matrix n n ℂ} (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 := by
  sorry

/-- **Necessity of noncommutativity for contractions (matrices).** A CHSH contraction tuple
with `2 < ‖T‖` is noncommuting in both parties: `A₀ A₁ ≠ A₁ A₀` and `B₀ B₁ ≠ B₁ B₀`. New in
this entry: the contraction form of the involution statement of PALOMAR-2026-08-19-000007. -/
theorem noncomm_of_chsh_norm_gt_two_of_contractions {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ A₁ B₀ B₁ : Matrix n n ℂ} (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hgt : 2 < ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖) :
    A₀ * A₁ ≠ A₁ * A₀ ∧ B₀ * B₁ ≠ B₁ * B₀ := by
  sorry

/-- **The Bell correlation of any state is at most `√2`.** For every density matrix `ρ`
(positive semidefinite, trace `1`) and every CHSH contraction tuple,
`(1/2)·|Re tr(ρ T)| ≤ √2` — the Summers–Werner normalization of the CHSH expectation. New in
this entry relative to the Lean prior art named here: the form for general cross-commuting
contractions on `Matrix n n ℂ`, with absolute value and the Summers–Werner normalization,
obtained from statement 1 through the expectation bound `|Re tr(ρ T)| ≤ ‖T‖` for self-adjoint
`T`. Lean prior art for the state-level constant: Lean-QIT's
`QIT.Bell.CHSH.ContractionModel.value_le_two_mul_sqrt_two` (QuAIR, Apache-2.0, in the library
since 2026-06-21) proves `Re tr(ρ T) ≤ 2√2` for Hermitian contractions in Kronecker form
`Aₓ ⊗ 1`, `1 ⊗ B_y` on a finite tensor product, by a sum-of-squares certificate; Physical
Superintelligence's `chshValue_le_sqrt_two` (per quartet) and `bellCorrelation_le_sqrt_two`
(the supremum) (2026-10-23) are the Hilbert-space form for states on commuting von Neumann
algebras, from the parallelogram bound. -/
theorem bell_correlation_le_sqrt_two {n : Type*} [Fintype n] [DecidableEq n]
    {ρ A₀ A₁ B₀ B₁ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    (1 / 2 : ℝ) * |(ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace.re| ≤ Real.sqrt 2 := by
  sorry

/-- **The classical bound for states under a commuting party.** If `A₀ A₁ = A₁ A₀` or
`B₀ B₁ = B₁ B₀`, then for every density matrix `ρ`, `(1/2)·|Re tr(ρ T)| ≤ 1`. New in this
entry: the state corollary of statement 2. -/
theorem bell_correlation_le_one_of_comm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ A₀ A₁ B₀ B₁ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    (1 / 2 : ℝ) * |(ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace.re| ≤ 1 := by
  sorry

namespace Hilbert

/-- **Tsirelson's bound for contractions on a Hilbert space.** For every CHSH contraction tuple
of bounded operators on a complete complex inner-product space `E` — self-adjoint, operator
norm at most `1`, cross-party commuting — `‖T‖ ≤ 2√2`. New in this entry: the proof, by the
same dilation on the iterated Hilbert sum `E ⊕₂ E ⊕₂ ⋯`; as a statement this is the
self-adjoint, cross-commuting case of statement 9 (and of PSI's
`norm_chshOp_le_two_sqrt_two`). -/
theorem chsh_norm_le_of_contractions {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : TsirelsonContractions.Hilbert.IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 * Real.sqrt 2 := by
  sorry

/-- **The classical bound for contractions on a Hilbert space under a commuting party.** If
`A₀ A₁ = A₁ A₀` or `B₀ B₁ = B₁ B₀`, then `‖T‖ ≤ 2`. New in this entry: the Hilbert-space form
of statement 2. -/
theorem chsh_norm_le_two_of_contractions_of_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : TsirelsonContractions.Hilbert.IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 := by
  sorry

/-- **Necessity of noncommutativity for contractions on a Hilbert space.** A CHSH contraction
tuple of bounded operators with `2 < ‖T‖` is noncommuting in both parties. New in this entry:
the Hilbert-space form of statement 3. -/
theorem noncomm_of_chsh_norm_gt_two_of_contractions {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : TsirelsonContractions.Hilbert.IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hgt : 2 < ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖) :
    A₀ * A₁ ≠ A₁ * A₀ ∧ B₀ * B₁ ≠ B₁ * B₀ := by
  sorry

end Hilbert

/-- **The parallelogram bound (restated).** Four bounded operators of norm at most `1` on a
complex inner-product space `H` (completeness not needed; PSI's Lean statement assumes
`[CompleteSpace H]`), with no self-adjointness and no commutation hypothesis, satisfy
`‖A₀ (B₀ + B₁) + A₁ (B₀ − B₁)‖ ≤ 2√2`. Folklore (the parallelogram law and
`(a + b)² ≤ 2(a² + b²)`); formalized in Lean by Physical Superintelligence
(`VacuumBellSeparation.norm_chshOp_le_two_sqrt_two`, 2026-10-23); proved independently in this
package. Included as the comparison point for statements 1 and 6: of the routes known to the
author (parallelogram; Lean-QIT's sum-of-squares certificate with defect terms; dilation) all
give the same constant `2√2`, and the parallelogram route does not give statements 2–3, 5 and
7–8 (they rest on the involution identity `T² = 4 + [A₀,A₁][B₁,B₀]`), which the dilation route
transfers here. -/
theorem chsh_norm_le_two_sqrt_two_of_contractions {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A₀ A₁ B₀ B₁ : H →L[ℂ] H)
    (hA₀ : ‖A₀‖ ≤ 1) (hA₁ : ‖A₁‖ ≤ 1) (hB₀ : ‖B₀‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) :
    ‖A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)‖ ≤ 2 * Real.sqrt 2 := by
  sorry

end TsirelsonContractions.Entry
