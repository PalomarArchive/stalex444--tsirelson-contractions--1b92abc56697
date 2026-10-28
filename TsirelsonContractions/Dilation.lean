module

public import Mathlib
public import TsirelsonContractions.Involutions

@[expose] public section

/-!
# S2 — The Halmos dilation of a self-adjoint contraction, finite-dimensional

For a self-adjoint contraction `A` (an `n × n` complex matrix with `Aᴴ = A` and
`‖A‖ ≤ 1` in the ℓ²-operator norm) the **defect** `R A = √(1 − A²)` is well defined
(positive semidefinite, by the continuous functional calculus), commutes with everything
that commutes with `A`, and the **Pauli dilation**

  `A ⊗ Z + R A ⊗ X`   (`Z = diag(1, −1)`, `X` = swap)

is a self-adjoint involution on `n × Fin 2` whose `(·,0),(·,0)` corner is `A`
(Halmos 1950).

## Design: one ancilla per observable

Two generic primitives are used throughout:

* `amp M = M ⊗ 1₂` — ampliation by one qubit (a unital \*-homomorphism);
* `pauliDil P Q = P ⊗ Z + Q ⊗ X` — the Pauli dilation of a *dilation pair* `(P, Q)`
  (self-adjoint, commuting, `P² + Q² = 1`).

The four observables of a CHSH experiment are dilated on **four distinct ancillas**
(`dil₁ … dil₄` on `Dil4 n = (((n × Fin 2) × Fin 2) × Fin 2) × Fin 2`).  This is
necessary, not cosmetic: with a single ancilla per party the dilations of a *commuting*
pair need not commute (`B₀ = 1, B₁ = 0` gives `1 ⊗ Z` and `1 ⊗ X`, which anticommute), so
the classical bound `‖T‖ ≤ 2` under a commuting party would not transfer.  With one
ancilla per observable every commutation relation among the four transfers to the
dilations (`dil₁_commute_dil₂`, …, `dil₃_commute_dil₄`).

The compression `compress4 = corner⁴` recovers the original CHSH operator
(`compress4_dil₁_mul_dil₃`, …) and does not increase the ℓ²-operator norm
(`l2_opNorm_compress4_le`).

The dilation transfer and the four-ancilla design were written for this package (2026-10-27),
relative to PALOMAR-2026-08-19-000007 and to the parallelogram bound; no proof of the contraction
case by this route was found in the sources surveyed (sweep of 2026-10-27/28: Mathlib at the pin,
PSI oqp-batch-2026, Isabelle/AFP, CoqQ, physlib, Lean-QuantumInfo, openai/math, QuAIR/Lean-QIT,
vidick/MIPRE-formalization, and a GitHub-wide code search for `IsCHSHTuple`, `Tsirelson`, `CHSH`
in Lean, Coq and Isabelle on 2026-10-28; separate ancillas per measurement are a standard device,
formalized for POVMs in MIPRE-formalization's `CommutingDilation.lean`, 2026-09-29); the
compression-norm lemma (`l2_opNorm_submatrix_le`) is standard.
-/

namespace TsirelsonContractions

open Matrix
open scoped Kronecker

/-! ## Pauli matrices -/

section Pauli

/-- Pauli `Z = diag(1, −1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Pauli `X` (the swap). -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

@[simp] theorem pauliZ_zero_zero : pauliZ 0 0 = 1 := by simp [pauliZ]
@[simp] theorem pauliX_zero_zero : pauliX 0 0 = 0 := by simp [pauliX]

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Z` and `X` anticommute. -/
theorem pauliZ_mul_pauliX_add : pauliZ * pauliX + pauliX * pauliZ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX]

theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

end Pauli

/-! ## Ampliation, Pauli dilation, corner compression (generic in the base index type) -/

section Generic

variable {m : Type*}

/-- Ampliation by one qubit: `M ↦ M ⊗ 1₂`. -/
def amp (M : Matrix m m ℂ) : Matrix (m × Fin 2) (m × Fin 2) ℂ :=
  M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

@[simp] theorem amp_mul [Fintype m] (M N : Matrix m m ℂ) : amp M * amp N = amp (M * N) := by
  unfold amp; rw [← mul_kronecker_mul, Matrix.one_mul]

@[simp] theorem amp_add (M N : Matrix m m ℂ) : amp (M + N) = amp M + amp N := by
  unfold amp; rw [add_kronecker]

@[simp] theorem amp_sub (M N : Matrix m m ℂ) : amp (M - N) = amp M - amp N := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [amp, sub_mul]

@[simp] theorem amp_one [DecidableEq m] : amp (1 : Matrix m m ℂ) = 1 := one_kronecker_one

theorem amp_conjTranspose (M : Matrix m m ℂ) : (amp M)ᴴ = amp Mᴴ := by
  unfold amp; rw [conjTranspose_kronecker, conjTranspose_one]

/-- Ampliation preserves commutation. -/
protected theorem _root_.Commute.amp [Fintype m] {M N : Matrix m m ℂ} (h : Commute M N) :
    Commute (amp M) (amp N) := by
  unfold Commute SemiconjBy; rw [amp_mul, amp_mul, h.eq]

/-- The Pauli dilation `P ⊗ Z + Q ⊗ X`. -/
def pauliDil (P Q : Matrix m m ℂ) : Matrix (m × Fin 2) (m × Fin 2) ℂ :=
  P ⊗ₖ pauliZ + Q ⊗ₖ pauliX

/-- A **dilation pair**: self-adjoint, commuting, `P² + Q² = 1`. -/
structure IsDilPair [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) : Prop where
  P_sa : Pᴴ = P
  Q_sa : Qᴴ = Q
  comm : P * Q = Q * P
  sq : P * P + Q * Q = 1

protected theorem IsDilPair.amp [Fintype m] [DecidableEq m] {P Q : Matrix m m ℂ} (h : IsDilPair P Q) :
    IsDilPair (amp P) (amp Q) where
  P_sa := by rw [amp_conjTranspose, h.P_sa]
  Q_sa := by rw [amp_conjTranspose, h.Q_sa]
  comm := by rw [amp_mul, amp_mul, h.comm]
  sq := by rw [amp_mul, amp_mul, ← amp_add, h.sq, amp_one]

/-- The Pauli dilation of a dilation pair is self-adjoint. -/
theorem IsDilPair.pauliDil_conjTranspose [Fintype m] [DecidableEq m] {P Q : Matrix m m ℂ} (h : IsDilPair P Q) :
    (pauliDil P Q)ᴴ = pauliDil P Q := by
  unfold pauliDil
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, h.P_sa, h.Q_sa,
    pauliZ_conjTranspose, pauliX_conjTranspose]

/-- The Pauli dilation of a dilation pair is an involution. -/
theorem IsDilPair.pauliDil_mul_self [Fintype m] [DecidableEq m] {P Q : Matrix m m ℂ} (h : IsDilPair P Q) :
    pauliDil P Q * pauliDil P Q = 1 := by
  unfold pauliDil
  rw [add_mul, mul_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, pauliZ_mul_self, pauliX_mul_self, ← h.comm]
  have e : (P * P) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (P * Q) ⊗ₖ (pauliZ * pauliX)
      + ((P * Q) ⊗ₖ (pauliX * pauliZ) + (Q * Q) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = (P * P + Q * Q) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        + (P * Q) ⊗ₖ (pauliZ * pauliX + pauliX * pauliZ) := by
    rw [add_kronecker, kronecker_add]; abel
  rw [e, h.sq, pauliZ_mul_pauliX_add, kronecker_zero, add_zero, one_kronecker_one]

/-- A Pauli dilation commutes with the ampliation of anything commuting with both entries. -/
theorem pauliDil_commute_amp [Fintype m] {P Q M : Matrix m m ℂ} (hP : Commute P M) (hQ : Commute Q M) :
    Commute (pauliDil P Q) (amp M) := by
  unfold Commute SemiconjBy pauliDil amp
  simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hP.eq, hQ.eq]

theorem amp_commute_pauliDil [Fintype m] {P Q M : Matrix m m ℂ} (hP : Commute M P) (hQ : Commute M Q) :
    Commute (amp M) (pauliDil P Q) :=
  (pauliDil_commute_amp hP.symm hQ.symm).symm

/-- The `(·,0),(·,0)` corner of a matrix on `m × Fin 2`. -/
def corner (M : Matrix (m × Fin 2) (m × Fin 2) ℂ) : Matrix m m ℂ :=
  M.submatrix (fun i => (i, 0)) (fun i => (i, 0))

@[simp] theorem corner_apply (M : Matrix (m × Fin 2) (m × Fin 2) ℂ) (i j : m) :
    corner M i j = M (i, 0) (j, 0) := rfl

@[simp] theorem corner_add (M N : Matrix (m × Fin 2) (m × Fin 2) ℂ) :
    corner (M + N) = corner M + corner N := by
  ext i j; simp

@[simp] theorem corner_sub (M N : Matrix (m × Fin 2) (m × Fin 2) ℂ) :
    corner (M - N) = corner M - corner N := by
  ext i j; simp

@[simp] theorem corner_amp (M : Matrix m m ℂ) : corner (amp M) = M := by
  ext i j; simp [amp]

@[simp] theorem corner_pauliDil (P Q : Matrix m m ℂ) : corner (pauliDil P Q) = P := by
  ext i j; simp [pauliDil]

@[simp] theorem corner_amp_mul [Fintype m] (M : Matrix m m ℂ) (X : Matrix (m × Fin 2) (m × Fin 2) ℂ) :
    corner (amp M * X) = M * corner X := by
  ext i j
  simp only [corner_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, amp,
    kronecker_apply]
  simp

@[simp] theorem corner_mul_amp [Fintype m] (X : Matrix (m × Fin 2) (m × Fin 2) ℂ) (M : Matrix m m ℂ) :
    corner (X * amp M) = corner X * M := by
  ext i j
  simp only [corner_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, amp,
    kronecker_apply]
  simp

end Generic

/-! ## Compression does not increase the ℓ²-operator norm -/

section Norm

open scoped Matrix.Norms.L2Operator

/-- A principal submatrix along an injection has ℓ²-operator norm at most that of the matrix:
`M.submatrix e e = Eᴴ M E` with `E` an isometric embedding. -/
theorem l2_opNorm_submatrix_le {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    [DecidableEq l] (M : Matrix m m ℂ) (e : l → m) (he : Function.Injective e) :
    ‖M.submatrix e e‖ ≤ ‖M‖ := by
  have hEH : ((1 : Matrix m m ℂ).submatrix (Equiv.refl m) e)ᴴ
      = (1 : Matrix m m ℂ).submatrix e (Equiv.refl m) := by
    rw [conjTranspose_submatrix, conjTranspose_one]
  have hE : M.submatrix e e = ((1 : Matrix m m ℂ).submatrix (Equiv.refl m) e)ᴴ * M
      * (1 : Matrix m m ℂ).submatrix (Equiv.refl m) e := by
    rw [hEH, one_submatrix_mul, mul_submatrix_one, submatrix_submatrix]
    simp
  have hEE : ((1 : Matrix m m ℂ).submatrix (Equiv.refl m) e)ᴴ
      * (1 : Matrix m m ℂ).submatrix (Equiv.refl m) e = 1 := by
    rw [hEH, one_submatrix_mul, submatrix_submatrix]
    simpa using submatrix_one e he
  have hnormE : ‖(1 : Matrix m m ℂ).submatrix (Equiv.refl m) e‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self ((1 : Matrix m m ℂ).submatrix (Equiv.refl m) e)
    rw [hEE] at h1
    have h2 : ‖(1 : Matrix l l ℂ)‖ ≤ 1 := norm_one_le_one
    nlinarith [norm_nonneg ((1 : Matrix m m ℂ).submatrix (Equiv.refl m) e)]
  rw [hE]
  calc ‖((1 : Matrix m m ℂ).submatrix (Equiv.refl m) e)ᴴ * M
        * (1 : Matrix m m ℂ).submatrix (Equiv.refl m) e‖
      ≤ ‖((1 : Matrix m m ℂ).submatrix (Equiv.refl m) e)ᴴ * M‖
        * ‖(1 : Matrix m m ℂ).submatrix (Equiv.refl m) e‖ := l2_opNorm_mul _ _
    _ ≤ ‖((1 : Matrix m m ℂ).submatrix (Equiv.refl m) e)ᴴ‖ * ‖M‖
        * ‖(1 : Matrix m m ℂ).submatrix (Equiv.refl m) e‖ := by
        gcongr; exact l2_opNorm_mul _ _
    _ = ‖(1 : Matrix m m ℂ).submatrix (Equiv.refl m) e‖ * ‖M‖
        * ‖(1 : Matrix m m ℂ).submatrix (Equiv.refl m) e‖ := by
        rw [l2_opNorm_conjTranspose]
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := by ring

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The corner compression does not increase the ℓ²-operator norm. -/
theorem l2_opNorm_corner_le (M : Matrix (m × Fin 2) (m × Fin 2) ℂ) : ‖corner M‖ ≤ ‖M‖ :=
  l2_opNorm_submatrix_le M _ (fun i j h => by simpa using h)

end Norm

/-! ## The defect operator `√(1 − A²)` -/

section Defect

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The defect operator `R A = √(1 − A²)`, via the continuous functional calculus
(`CFC.sqrt`); it is the junk value `0` unless `1 − A²` is positive semidefinite. -/
noncomputable def defect (A : Matrix n n ℂ) : Matrix n n ℂ := CFC.sqrt (1 - A * A)

/-- A self-adjoint contraction satisfies `A² ≤ 1` in the Loewner order. -/
theorem mul_self_le_one_of_norm_le_one {A : Matrix n n ℂ} (hA : IsSelfAdjoint A)
    (hA1 : ‖A‖ ≤ 1) : A * A ≤ 1 := by
  have h0 : 0 ≤ A * A := by simpa [hA.star_eq] using star_mul_self_nonneg A
  have hn : ‖A * A‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := A)
    rw [hA.star_eq] at h
    rw [h]; nlinarith [norm_nonneg A]
  exact (CStarAlgebra.mem_Icc_iff_norm_le_one.mpr ⟨h0, hn⟩).2

theorem one_sub_mul_self_nonneg {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    0 ≤ 1 - A * A :=
  sub_nonneg.mpr (mul_self_le_one_of_norm_le_one hA hA1)

theorem defect_nonneg (A : Matrix n n ℂ) : 0 ≤ defect A := CFC.sqrt_nonneg _

theorem defect_isSelfAdjoint (A : Matrix n n ℂ) : IsSelfAdjoint (defect A) :=
  IsSelfAdjoint.of_nonneg (defect_nonneg A)

theorem defect_conjTranspose (A : Matrix n n ℂ) : (defect A)ᴴ = defect A :=
  (defect_isSelfAdjoint A).star_eq

/-- `R A² = 1 − A²` for a self-adjoint contraction. -/
theorem defect_mul_self {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    defect A * defect A = 1 - A * A :=
  CFC.sqrt_mul_sqrt_self _ (one_sub_mul_self_nonneg hA hA1)

theorem mul_self_add_defect_mul_self {A : Matrix n n ℂ} (hA : IsSelfAdjoint A)
    (hA1 : ‖A‖ ≤ 1) : A * A + defect A * defect A = 1 := by
  rw [defect_mul_self hA hA1, add_sub_cancel]

/-- **Defects commute with commutants**: if `A` commutes with `B`, so does `R A`
(`Commute.cfc_nnreal`; no self-adjointness needed). -/
theorem commute_defect {A B : Matrix n n ℂ} (h : Commute A B) : Commute (defect A) B := by
  have h1 : Commute (1 - A * A) B := (Commute.one_left B).sub_left (h.mul_left h)
  unfold defect
  rw [CFC.sqrt_eq_cfc]
  exact h1.cfc_nnreal _

/-- All four commutations among `A, R A, B, R B` follow from `A B = B A`. -/
theorem commute_defect_all {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (defect A) B ∧ Commute A (defect B) ∧ Commute (defect A) (defect B) :=
  ⟨commute_defect h, (commute_defect h.symm).symm,
    (commute_defect (commute_defect h).symm).symm⟩

/-- `(A, R A)` is a dilation pair for every self-adjoint contraction `A`. -/
theorem isDilPair_defect {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    IsDilPair A (defect A) where
  P_sa := hA.star_eq
  Q_sa := defect_conjTranspose A
  comm := (commute_defect (Commute.refl A)).symm.eq
  sq := mul_self_add_defect_mul_self hA hA1

/-- **The Halmos dilation**, single ancilla: `A ⊗ Z + R A ⊗ X`. -/
noncomputable def halmos (A : Matrix n n ℂ) : Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  pauliDil A (defect A)

theorem halmos_conjTranspose {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    (halmos A)ᴴ = halmos A :=
  (isDilPair_defect hA hA1).pauliDil_conjTranspose

theorem halmos_mul_self {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    halmos A * halmos A = 1 :=
  (isDilPair_defect hA hA1).pauliDil_mul_self

/-- The compression of the Halmos dilation is `A` itself. -/
theorem corner_halmos (A : Matrix n n ℂ) : corner (halmos A) = A := corner_pauliDil _ _

/-- Entry form of the compression identity: `(halmos A) (i,0) (j,0) = A i j`. -/
theorem halmos_apply_zero_zero (A : Matrix n n ℂ) (i j : n) : halmos A (i, 0) (j, 0) = A i j := by
  have := congrFun (congrFun (corner_halmos A) i) j
  simpa using this

end Defect

/-! ## Four ancillas: one per observable -/

section FourAncilla

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Index type of the four-ancilla dilation space `n ⊗ (ℂ²)⊗⁴`. -/
abbrev Dil4 (n : Type*) := (((n × Fin 2) × Fin 2) × Fin 2) × Fin 2

/-- Alice's first observable, dilated on ancilla 1. -/
noncomputable def dil₁ (A : Matrix n n ℂ) : Matrix (Dil4 n) (Dil4 n) ℂ :=
  amp (amp (amp (pauliDil A (defect A))))

/-- Alice's second observable, dilated on ancilla 2. -/
noncomputable def dil₂ (A : Matrix n n ℂ) : Matrix (Dil4 n) (Dil4 n) ℂ :=
  amp (amp (pauliDil (amp A) (amp (defect A))))

/-- Bob's first observable, dilated on ancilla 3. -/
noncomputable def dil₃ (B : Matrix n n ℂ) : Matrix (Dil4 n) (Dil4 n) ℂ :=
  amp (pauliDil (amp (amp B)) (amp (amp (defect B))))

/-- Bob's second observable, dilated on ancilla 4. -/
noncomputable def dil₄ (B : Matrix n n ℂ) : Matrix (Dil4 n) (Dil4 n) ℂ :=
  pauliDil (amp (amp (amp B))) (amp (amp (amp (defect B))))

/-- Four-fold corner compression `Dil4 n → n`. -/
def compress4 (M : Matrix (Dil4 n) (Dil4 n) ℂ) : Matrix n n ℂ :=
  corner (corner (corner (corner M)))

/-! ### Self-adjoint involutions -/

theorem dil₁_conjTranspose {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    (dil₁ A)ᴴ = dil₁ A := by
  unfold dil₁
  rw [amp_conjTranspose, amp_conjTranspose, amp_conjTranspose,
    (isDilPair_defect hA hA1).pauliDil_conjTranspose]

theorem dil₂_conjTranspose {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    (dil₂ A)ᴴ = dil₂ A := by
  unfold dil₂
  rw [amp_conjTranspose, amp_conjTranspose, (isDilPair_defect hA hA1).amp.pauliDil_conjTranspose]

theorem dil₃_conjTranspose {B : Matrix n n ℂ} (hB : IsSelfAdjoint B) (hB1 : ‖B‖ ≤ 1) :
    (dil₃ B)ᴴ = dil₃ B := by
  unfold dil₃
  rw [amp_conjTranspose, (isDilPair_defect hB hB1).amp.amp.pauliDil_conjTranspose]

theorem dil₄_conjTranspose {B : Matrix n n ℂ} (hB : IsSelfAdjoint B) (hB1 : ‖B‖ ≤ 1) :
    (dil₄ B)ᴴ = dil₄ B := by
  unfold dil₄
  rw [(isDilPair_defect hB hB1).amp.amp.amp.pauliDil_conjTranspose]

theorem dil₁_mul_self {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    dil₁ A * dil₁ A = 1 := by
  unfold dil₁
  rw [amp_mul, amp_mul, amp_mul, (isDilPair_defect hA hA1).pauliDil_mul_self, amp_one, amp_one,
    amp_one]

theorem dil₂_mul_self {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    dil₂ A * dil₂ A = 1 := by
  unfold dil₂
  rw [amp_mul, amp_mul, (isDilPair_defect hA hA1).amp.pauliDil_mul_self, amp_one, amp_one]

theorem dil₃_mul_self {B : Matrix n n ℂ} (hB : IsSelfAdjoint B) (hB1 : ‖B‖ ≤ 1) :
    dil₃ B * dil₃ B = 1 := by
  unfold dil₃
  rw [amp_mul, (isDilPair_defect hB hB1).amp.amp.pauliDil_mul_self, amp_one]

theorem dil₄_mul_self {B : Matrix n n ℂ} (hB : IsSelfAdjoint B) (hB1 : ‖B‖ ≤ 1) :
    dil₄ B * dil₄ B = 1 := by
  unfold dil₄
  rw [(isDilPair_defect hB hB1).amp.amp.amp.pauliDil_mul_self]

/-! ### Commutation transfers (every pair, since every observable has its own ancilla) -/

theorem dil₁_commute_dil₂ {A A' : Matrix n n ℂ} (h : Commute A A') :
    Commute (dil₁ A) (dil₂ A') := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₁ dil₂
  exact ((amp_commute_pauliDil (pauliDil_commute_amp h h1) (pauliDil_commute_amp h2 h3)).amp).amp

theorem dil₁_commute_dil₃ {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (dil₁ A) (dil₃ B) := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₁ dil₃
  exact (amp_commute_pauliDil (pauliDil_commute_amp h h1).amp
    (pauliDil_commute_amp h2 h3).amp).amp

theorem dil₁_commute_dil₄ {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (dil₁ A) (dil₄ B) := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₁ dil₄
  exact amp_commute_pauliDil (pauliDil_commute_amp h h1).amp.amp
    (pauliDil_commute_amp h2 h3).amp.amp

theorem dil₂_commute_dil₃ {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (dil₂ A) (dil₃ B) := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₂ dil₃
  exact (amp_commute_pauliDil (pauliDil_commute_amp h.amp h1.amp)
    (pauliDil_commute_amp h2.amp h3.amp)).amp

theorem dil₂_commute_dil₄ {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (dil₂ A) (dil₄ B) := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₂ dil₄
  exact amp_commute_pauliDil (pauliDil_commute_amp h.amp h1.amp).amp
    (pauliDil_commute_amp h2.amp h3.amp).amp

theorem dil₃_commute_dil₄ {B B' : Matrix n n ℂ} (h : Commute B B') :
    Commute (dil₃ B) (dil₄ B') := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₃ dil₄
  exact amp_commute_pauliDil (pauliDil_commute_amp h.amp.amp h1.amp.amp)
    (pauliDil_commute_amp h2.amp.amp h3.amp.amp)

/-! ### Compression identities -/

omit [Fintype n] [DecidableEq n] in
@[simp] theorem compress4_add (M N : Matrix (Dil4 n) (Dil4 n) ℂ) :
    compress4 (M + N) = compress4 M + compress4 N := by
  simp [compress4]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem compress4_sub (M N : Matrix (Dil4 n) (Dil4 n) ℂ) :
    compress4 (M - N) = compress4 M - compress4 N := by
  simp [compress4]

theorem compress4_dil₁_mul_dil₃ (A B : Matrix n n ℂ) : compress4 (dil₁ A * dil₃ B) = A * B := by
  simp [compress4, dil₁, dil₃]

theorem compress4_dil₁_mul_dil₄ (A B : Matrix n n ℂ) : compress4 (dil₁ A * dil₄ B) = A * B := by
  simp [compress4, dil₁, dil₄]

theorem compress4_dil₂_mul_dil₃ (A B : Matrix n n ℂ) : compress4 (dil₂ A * dil₃ B) = A * B := by
  simp [compress4, dil₂, dil₃]

theorem compress4_dil₂_mul_dil₄ (A B : Matrix n n ℂ) : compress4 (dil₂ A * dil₄ B) = A * B := by
  simp [compress4, dil₂, dil₄]

/-- Compression does not increase the ℓ²-operator norm. -/
theorem l2_opNorm_compress4_le (M : Matrix (Dil4 n) (Dil4 n) ℂ) : ‖compress4 M‖ ≤ ‖M‖ :=
  (l2_opNorm_corner_le _).trans ((l2_opNorm_corner_le _).trans
    ((l2_opNorm_corner_le _).trans (l2_opNorm_corner_le _)))

end FourAncilla

end TsirelsonContractions
