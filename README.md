# tsirelson-contractions

A standalone Lean 4 / Mathlib package, kernel-checked, that transfers the exact CHSH constants
for self-adjoint involutions to self-adjoint contractions by dilation, and derives the state
corollary.

* **The involution constants** are the author's registered entry PALOMAR-2026-08-19-000007
  (https://palomar-registry.org/entry.html?id=PALOMAR-2026-08-19-000007; stalex444/pdt-lean,
  branch `norm-entry`, library `PdtTsirelsonExact.lean`, namespace `PDT`; registered compared
  names `TsirelsonTightness.chsh_norm_le`, `chsh_norm_of_comm`, `noncomm_of_chsh_norm_gt_two`;
  v1 commit `22b7d810`, v2 commit `0dae307f`): for any
  Mathlib `IsCHSHTuple` (self-adjoint involutions, cross-party commuting) in a C\*-normed ring,
  `‖T‖ ≤ 2√2`, `‖T‖ = 2` under a commuting party (the equality in a nontrivial real C\*-normed
  algebra; the `≤` forms in every C\*-normed ring), and `‖T‖ > 2 ⇒` both parties noncommuting.
  They are re-proved here (`Involutions.lean`) as library support and are not compared.
* **The parallelogram bound for contractions** — `‖A₀(B₀+B₁) + A₁(B₀−B₁)‖ ≤ 2√2` for operators
  of norm `≤ 1` on any complex inner-product space (completeness not needed; PSI's Lean statement
  assumes a Hilbert space), with no self-adjointness and no commutation — is folklore;
  it was formalized in Lean by Physical Superintelligence (PSI,
  `VacuumBellSeparation.norm_chshOp_le_two_sqrt_two`, 2026-10-23, Apache-2.0), together with the
  state-level corollary `(1/2)|ω(T)| ≤ √2` (states on commuting von Neumann algebras). It is
  restated and re-proved here
  (`Parallelogram.lean`, no code copied) as the comparison point.

The bridge is the **Halmos dilation** `A ↦ A ⊗ Z + √(1−A²) ⊗ X`, which turns a self-adjoint
contraction into a self-adjoint involution whose compression is `A`. Dilating each of the four
CHSH observables on **its own ancilla** makes every commutation relation transfer, so the dilated
quadruple is a Mathlib `IsCHSHTuple`, and compression does not increase the operator norm. Hence
every involution theorem transfers to contractions — including the classical bound `2` under a
commuting party and the necessity of noncommutativity, which the parallelogram argument does not
give.

Pin: Lean `leanprover/lean4:v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`
(required in git form in `lakefile.toml`). `lake build` → exit 0; the only `sorry` tokens are the
nine deliberate placeholders of `Challenge.lean`; every theorem of the library and of
`Solution.lean` depends on at most `[propext, Classical.choice, Quot.sound]` (`AxiomAudit.lean`
prints the audit for 135 named library declarations and the nine compared theorems; see
`BUILD.txt`).

## The comparison surface

`Challenge.lean` (imports Mathlib only; nine statements, each with a `sorry` placeholder)
and `Solution.lean` (proves each by the library theorem), compared through `comparator.json`.
The three definitions the statements use — `IsCHSHContractionTuple` (matrices),
`IsDensityMatrix`, `Hilbert.IsCHSHContractionTuple` (bounded operators) — are copied verbatim
into `Challenge.lean` between `-- verbatim:` markers; `scripts/check_challenge_definitions.py`
checks the copies byte for byte. `comparator.json` lists no `definition_names`: the comparator's
closure walk reaches the three structures from the theorem types and requires each reached
declaration to be identical in both exports, so the same-named copies are compared without being
listed, and the script enforces their byte-identity at source level. `T` denotes `A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁`
(Mathlib's `IsCHSHTuple` convention); matrices carry the ℓ²-operator norm. The Mathlib
definitions the statements import (the scoped ℓ²-operator norm through `Matrix.toEuclideanCLM`,
`Matrix.PosSemidef` under `ComplexOrder`, `IsSelfAdjoint` and `ContinuousLinearMap.adjoint`,
`Matrix.trace`, the operator norm, `WithLp 2`, `IsCHSHTuple`) are quoted verbatim from the pinned
source with permalinks in `MATHLIB_DEFINITIONS.md`, and `DefinitionAudit.lean` (a default build
target, Mathlib only, not compared) kernel-checks the facts about them the account relies on.

| # | `TsirelsonContractions.Entry.…` | statement | attribution |
|---|---|---|---|
| 1 | `chsh_norm_le_of_contractions` | CHSH contraction tuple of `n × n` matrices ⇒ `‖T‖ ≤ 2√2` | statement: a case of 9 (cf. `chsh_norm_le_of_norm_le_one`); new: the dilation proof from the involution bound |
| 2 | `chsh_norm_le_two_of_contractions_of_comm` | … and `A₀A₁ = A₁A₀` or `B₀B₁ = B₁B₀` ⇒ `‖T‖ ≤ 2` | new: contraction form of the exact constant `2` |
| 3 | `noncomm_of_chsh_norm_gt_two_of_contractions` | `2 < ‖T‖` ⇒ `A₀A₁ ≠ A₁A₀ ∧ B₀B₁ ≠ B₁B₀` | new |
| 4 | `bell_correlation_le_sqrt_two` | density matrix `ρ` ⇒ `(1/2)·\|Re tr(ρT)\| ≤ √2` | new in the stated form (general cross-commuting matrices, absolute value, SW normalization, by dilation); Kronecker-form `Re tr(ρT) ≤ 2√2` for Hermitian contractions is in Lean-QIT (`ContractionModel.value_le_two_mul_sqrt_two`, 2026-06-21, SOS); Hilbert-space state form in PSI (2026-10-23) |
| 5 | `bell_correlation_le_one_of_comm` | … under a commuting party, `≤ 1` | new |
| 6 | `Hilbert.chsh_norm_le_of_contractions` | bounded operators on a complete complex inner-product space ⇒ `‖T‖ ≤ 2√2` | statement: the self-adjoint, cross-commuting case of 9 (and of PSI's `norm_chshOp_le_two_sqrt_two`); new: the dilation proof from the involution bound |
| 7 | `Hilbert.chsh_norm_le_two_of_contractions_of_comm` | … under a commuting party, `‖T‖ ≤ 2` | new |
| 8 | `Hilbert.noncomm_of_chsh_norm_gt_two_of_contractions` | `2 < ‖T‖` ⇒ both parties noncommuting | new |
| 9 | `chsh_norm_le_two_sqrt_two_of_contractions` | four operators of norm `≤ 1`, no further hypothesis ⇒ `‖A₀(B₀+B₁) + A₁(B₀−B₁)‖ ≤ 2√2` | restated: folklore; Lean statement by PSI 2026-10-23; independent proof |

"New" means new relative to PALOMAR-2026-08-19-000007 and to the Lean prior art named under
Attribution (the parallelogram bound; Lean-QIT's Kronecker-form state bound for contractions): the
bounds themselves are classical (Tsirelson 1980; the commuting-algebra bound as used by Summers
and Werner 1987); what is new is their derivation from the involution constants by dilation.
Statements 2–3, 5 and 7–8 are not consequences of the parallelogram bound, while 1 and 6 are
(they are compared as the hooks for the state corollary and the Hilbert form, and their novelty
is the route only), and 4 is statement 1 together with the standard expectation bound
`|Re tr(ρT)| ≤ ‖T‖` (new in its stated form only; see row 4).

## Library (namespace `TsirelsonContractions`)

### S1 — `Parallelogram.lean` (restated)
* `chsh_norm_le_two_sqrt_two_of_contractions` — for `A₀ A₁ B₀ B₁ : H →L[ℂ] H` on a complex
  inner-product space (completeness not needed), `‖Aᵢ‖ ≤ 1`, `‖Bⱼ‖ ≤ 1` ⇒
  `‖A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)‖ ≤ 2 * √2`. Own proof (parallelogram law).
* `chsh_norm_le_two_sqrt_two_of_contractions'` — the same in the expanded `T` form.

### Involutions — `Involutions.lean` (port of `PdtTsirelsonExact`, re-proved at this pin)
`chsh_sa`, `chsh_mul_self` (`T² = 4 + [A₀,A₁][B₁,B₀]`), `norm_eq_one_of_selfAdjoint_involution`,
`chsh_norm_le` (`‖T‖ ≤ 2√2`), `chsh_norm_of_comm` (`‖T‖ = 2`), `noncomm_of_chsh_norm_gt_two`.
Sharpenings for the transfer (no `Nontrivial` needed): `norm_one_le_one`,
`norm_le_one_of_selfAdjoint_involution`, `chsh_norm_le_two_of_comm`.

### S2 — `Dilation.lean` (written for this package)
* `defect A := CFC.sqrt (1 - A * A)`; `mul_self_le_one_of_norm_le_one` (`‖A‖ ≤ 1 ⇒ A² ≤ 1`),
  `defect_mul_self` (`R² = 1 − A²`), `defect_nonneg`, `commute_defect`
  (`A B = B A ⇒ R_A B = B R_A`, via `Commute.cfc_nnreal`).
* `halmos A := A ⊗ₖ Z + defect A ⊗ₖ X` on `n × Fin 2`: `halmos_conjTranspose`,
  `halmos_mul_self` (`= 1`), `corner_halmos` / `halmos_apply_zero_zero` (compression is `A`).
* Generic primitives: `amp M = M ⊗ₖ 1₂` (a unital \*-hom: `amp_mul`, `amp_one`,
  `amp_conjTranspose`, `Commute.amp`), `pauliDil P Q = P ⊗ₖ Z + Q ⊗ₖ X` for a *dilation pair*
  (`IsDilPair`: self-adjoint, commuting, `P² + Q² = 1` — `IsDilPair.pauliDil_mul_self`,
  `IsDilPair.pauliDil_conjTranspose`, `pauliDil_commute_amp`), and the corner compression
  `corner` (`corner_amp`, `corner_pauliDil`, `corner_amp_mul`, `corner_mul_amp`).
* Four ancillas `dil₁ … dil₄` on `Dil4 n = (((n × Fin 2) × Fin 2) × Fin 2) × Fin 2`:
  `dilᵢ_conjTranspose`, `dilᵢ_mul_self`, and all six commutation transfers
  `dil₁_commute_dil₂`, `dil₁_commute_dil₃`, `dil₁_commute_dil₄`, `dil₂_commute_dil₃`,
  `dil₂_commute_dil₄`, `dil₃_commute_dil₄` from `A B = B A`.
* `l2_opNorm_submatrix_le` (a principal submatrix along an injection has no larger
  ℓ²-operator norm: `M.submatrix e e = Eᴴ M E`), `l2_opNorm_compress4_le`,
  `compress4_dilᵢ_mul_dilⱼ = A * B`.

### S3 — `Transfer.lean` (written for this package; the transfer)
`IsCHSHContractionTuple A₀ A₁ B₀ B₁` := self-adjoint, `‖·‖ ≤ 1`, four cross-commutations
(`isCHSHContractionTuple_of_isCHSHTuple`: every involution tuple is one).
* (a) `IsCHSHContractionTuple.dil` — `IsCHSHTuple (dil₁ A₀) (dil₂ A₁) (dil₃ B₀) (dil₄ B₁)`.
* (b) `chsh_norm_le_chsh_dil_norm` — `‖T‖ ≤ ‖T̃‖` (no hypothesis at all on the matrices).
* (c) `chsh_norm_le_of_contractions` — `‖T‖ ≤ 2√2` by the involution route;
  `chsh_norm_le_two_of_contractions_of_comm` — `‖T‖ ≤ 2` if `A₀A₁ = A₁A₀` or `B₀B₁ = B₁B₀`.
* (d) `noncomm_of_chsh_norm_gt_two_of_contractions` — `2 < ‖T‖ ⇒ A₀A₁ ≠ A₁A₀ ∧ B₀B₁ ≠ B₁B₀`.
* For comparison, `chsh_norm_le_of_norm_le_one` is S1 for matrices (no self-adjointness or
  commutation), transported along `Matrix.toEuclideanCLM`.

### S4 — `State.lean` (written for this package; the Summers–Werner normalization, matrix form)
* `abs_re_trace_mul_le_norm` — for `ρ` PSD with `tr ρ = 1` and `T` self-adjoint,
  `|Re tr(ρT)| ≤ ‖T‖` (`norm_trace_mul_le_norm` in norm form).
* `trace_mul_eq_re` / `trace_mul_chsh_real` — cross-commutation makes `T` self-adjoint
  (`IsCHSHContractionTuple.chsh_isSelfAdjoint`), so `tr(ρT)` is real.
* `bell_correlation_le_sqrt_two` — `(1/2)·|Re tr(ρT)| ≤ √2` for every density matrix and
  CHSH contraction tuple; `bell_correlation_le_one_of_comm` — `≤ 1` under a commuting party;
  `noncomm_of_bell_correlation_gt_one`.

### S5 — `HilbertDilation.lean` (written for this package; the transfer on an arbitrary complex Hilbert space)
Namespace `TsirelsonContractions.Hilbert`. For `E` a complete complex inner-product space,
the same development for `E →L[ℂ] E`, with the ampliation on the Hilbert sum
`Sq E = WithLp 2 (E × E)`: `amp A = A ⊕ A`, `pauliDil P Q = [[P, Q], [Q, −P]]`,
`corner` = compression to the first summand (`opNorm_corner_le`), `defect A = CFC.sqrt (1 - A * A)`
in the C\*-algebra `E →L[ℂ] E` (Loewner order), `halmos A` (`halmos_isSelfAdjoint`,
`halmos_mul_self`, `corner_halmos`), four ancillas `dil₁ … dil₄` on `Sq4 E` with all six
commutation transfers, and
* `IsCHSHContractionTuple.dil` — the dilated quadruple is an `IsCHSHTuple`;
* `chsh_norm_le_chsh_dil_norm` — `‖T‖ ≤ ‖T̃‖`;
* `chsh_norm_le_of_contractions` — `‖T‖ ≤ 2√2` by the involution route;
* `chsh_norm_le_two_of_contractions_of_comm` — `‖T‖ ≤ 2` under a commuting party;
* `noncomm_of_chsh_norm_gt_two_of_contractions`.

This is the operator-algebraic form of the transfer: operators of norm `≤ 1` on `H` and the
involution theorems meet on `Sq4 H`.

## Why four ancillas, not two
With one ancilla per *party* the dilations of a commuting pair need not commute:
`B₀ = 1, B₁ = 0` dilate to `1 ⊗ Z` and `1 ⊗ X`, which anticommute. So S3(c′)/(d) — the
classical bound and the necessity of noncommutativity — would not transfer. The obstruction is
not only that the hypothesis fails to transfer: for `A₀ = Z`, `A₁ = X`, `B₀ = 1`, `B₁ = 0` one
has `‖T‖ = √2 ≤ 2`, while the one-ancilla-per-party dilated CHSH operator has norm `2√2`, so
the bound `2` cannot be read off that dilation at all. One ancilla
per *observable* makes every pairwise commutation transfer (`Dilation.lean`, six lemmas).

## Attribution
* Parallelogram bound (S1): folklore; Lean statement by PSI, 2026-10-23
  (`VacuumBellSeparation`, Apache-2.0; stated under `[CompleteSpace H]`, which statement 9 here
  drops). Restated and re-proved here, no code copied. PSI's `chshValue_le_sqrt_two` (per
  quartet) and `bellCorrelation_le_sqrt_two` (the supremum) — states on commuting von Neumann
  algebras, from the parallelogram bound — are the Hilbert-space prior art for the state-level
  `√2`; `bell_correlation_le_sqrt_two` here is the matrix form by the dilation route. Lean-QIT
  (QuAIR, Apache-2.0) has the matrix, Kronecker-form state bound `Re tr(ρT) ≤ 2√2` for Hermitian
  contractions (`QIT.Bell.CHSH.ContractionModel.value_le_two_mul_sqrt_two`, in the library since
  2026-06-21; sum-of-squares certificate with defect terms), with no operator-norm,
  commuting-party or noncommutativity statement.
* Exact constants for involutions: the author's registered entry PALOMAR-2026-08-19-000007;
  `Involutions.lean` ports those proofs at this pin. The involution case for complex matrices
  is also machine-checked in Isabelle/HOL (Echenim, Mhalla and Mori, AFP `TsirelsonBound`,
  2023), whose hypothesis `CHSH_cond` requires `A0 * A0 = 1` and so does not cover
  contractions.
* Halmos dilation: P. R. Halmos, *Normal dilations and extensions of operators*,
  Summa Brasil. Math. 2 (1950). The dilation transfer, the four-ancilla design and the state
  corollary were written for this package (2026-10-27); the commutation-preserving,
  one-ancilla-per-measurement Halmos–Naimark dilation of POVMs to projective measurements is
  formalized in Lean in vidick/MIPRE-formalization (`MIPRE/Foundations/CommutingDilation.lean`,
  `HalmosDilation.lean`, 2026-09-29), not for CHSH bounds and without intra-party commutation
  transfer; separate ancillas per measurement are a standard device, and what is specific here is
  that they preserve intra-party commutation and so carry the commuting-party bound. Relative to
  PALOMAR-2026-08-19-000007 and to the parallelogram bound, no proof of the contraction case by
  this route was found in the sources surveyed (sweep of 2026-10-27/28: Mathlib at the pin, PSI
  oqp-batch-2026, Isabelle/AFP, CoqQ, physlib, Lean-QuantumInfo, openai/math, QuAIR/Lean-QIT,
  vidick/MIPRE-formalization, and a GitHub-wide code search for `IsCHSHTuple`, `Tsirelson`,
  `CHSH` (Lean, Coq, Isabelle) on 2026-10-28); Lean-QIT proves the Kronecker-form state-level
  `2√2` for Hermitian contractions by a sum-of-squares certificate (not by dilation; no
  commuting-party or noncommutativity statement); the compression-norm lemma is standard.

## Layout
```
Challenge.lean           statement of record (imports Mathlib only; nine placeholders)
Solution.lean            proofs by the library theorems; prints the axiom audit
comparator.json          the nine compared names and the permitted axioms
formalization.yaml       metadata (formalization.yaml v0.4)
TsirelsonContractions/   the library: Parallelogram, Involutions, Dilation, Transfer,
                         State, HilbertDilation
AxiomAudit.lean          #print axioms for the library and the compared theorems
MATHLIB_DEFINITIONS.md   the pinned Mathlib definitions the statements import, quoted verbatim
                         with permalinks
DefinitionAudit.lean     kernel-checked facts about those definitions (Mathlib only; not compared)
scripts/check_challenge_definitions.py   verbatim-copy and placeholder-count check
BUILD.txt, SHA256SUMS.txt                build record and source hashes
```

## Build
```
lake exe cache get   # Mathlib cache at the pinned rev
lake build           # targets: TsirelsonContractions, Challenge, Solution, AxiomAudit, DefinitionAudit
python3 scripts/check_challenge_definitions.py
```
