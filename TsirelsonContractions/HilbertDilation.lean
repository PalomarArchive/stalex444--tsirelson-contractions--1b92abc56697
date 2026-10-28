module

public import Mathlib
public import TsirelsonContractions.Involutions

@[expose] public section

/-!
# S5 — The dilation transfer on an arbitrary complex Hilbert space

The same development as `Dilation.lean` / `Transfer.lean`, for bounded operators
`E →L[ℂ] E` on a complete complex inner-product space `E`, with the one-qubit ampliation
living on the Hilbert sum `Sq E = WithLp 2 (E × E)`:

* `amp A = A ⊕ A`, `pauliDil P Q = [[P, Q], [Q, −P]]`, `corner M` = the compression of `M`
  to the first summand — all continuous linear maps on `Sq E`;
* `defect A = √(1 − A²)` via the continuous functional calculus in the C\*-algebra
  `E →L[ℂ] E` with its Loewner order;
* four ancillas `dil₁ … dil₄` on `Sq4 E = Sq (Sq (Sq (Sq E)))`, one per observable;
* the transfer theorems `chsh_norm_le_of_contractions`,
  `chsh_norm_le_two_of_contractions_of_comm`, `noncomm_of_chsh_norm_gt_two_of_contractions`
  for an `IsCHSHContractionTuple` of operators.

Everything here lives in namespace `TsirelsonContractions.Hilbert`; the names deliberately
mirror the matrix development.  Written for this package (2026-10-27), relative to
PALOMAR-2026-08-19-000007 and to the parallelogram bound; no proof of the contraction case by
this route was found in the sources surveyed (sweep of 2026-10-27/28: Mathlib at the pin, PSI
oqp-batch-2026, Isabelle/AFP, CoqQ, physlib, Lean-QuantumInfo, openai/math, QuAIR/Lean-QIT,
vidick/MIPRE-formalization, and a GitHub-wide code search for `IsCHSHTuple`, `Tsirelson`,
`CHSH` in Lean, Coq and Isabelle on 2026-10-28); the compression-norm lemma
(`opNorm_corner_le`) is standard.
-/

namespace TsirelsonContractions.Hilbert

open ContinuousLinearMap WithLp
open scoped InnerProductSpace

/-- The Hilbert sum `E ⊕₂ E`. -/
abbrev Sq (E : Type*) := WithLp 2 (E × E)

/-! ## Block operators on `E ⊕₂ E` -/

section Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A block operator on `E ⊕₂ E` from a continuous linear map on `E × E`. -/
noncomputable def ofBlock (F : E × E →L[ℂ] E × E) : Sq E →L[ℂ] Sq E :=
  ((prodContinuousLinearEquiv 2 ℂ E E).symm : E × E →L[ℂ] Sq E) ∘L F ∘L
    ((prodContinuousLinearEquiv 2 ℂ E E) : Sq E →L[ℂ] E × E)

@[simp] theorem ofBlock_apply (F : E × E →L[ℂ] E × E) (v : Sq E) :
    ofBlock F v = toLp 2 (F (ofLp v)) := rfl

/-- Ampliation by one qubit: `A ⊕ A`. -/
noncomputable def amp (A : E →L[ℂ] E) : Sq E →L[ℂ] Sq E := ofBlock (A.prodMap A)

/-- The Pauli dilation `[[P, Q], [Q, −P]]`. -/
noncomputable def pauliDil (P Q : E →L[ℂ] E) : Sq E →L[ℂ] Sq E :=
  ofBlock ((P.coprod Q).prod (Q.coprod (-P)))

/-- Inclusion of the first summand. -/
noncomputable def inl₂ : E →L[ℂ] Sq E :=
  ((prodContinuousLinearEquiv 2 ℂ E E).symm : E × E →L[ℂ] Sq E) ∘L ContinuousLinearMap.inl ℂ E E

/-- Compression to the first summand. -/
noncomputable def corner (M : Sq E →L[ℂ] Sq E) : E →L[ℂ] E :=
  WithLp.fstL 2 ℂ E E ∘L M ∘L inl₂

@[simp] theorem amp_apply (A : E →L[ℂ] E) (v : Sq E) :
    amp A v = toLp 2 (A v.fst, A v.snd) := rfl

@[simp] theorem pauliDil_apply (P Q : E →L[ℂ] E) (v : Sq E) :
    pauliDil P Q v = toLp 2 (P v.fst + Q v.snd, Q v.fst - P v.snd) := by
  simp [pauliDil, sub_eq_add_neg]

@[simp] theorem inl₂_apply (x : E) : inl₂ x = toLp 2 (x, 0) := rfl

@[simp] theorem corner_apply (M : Sq E →L[ℂ] Sq E) (x : E) :
    corner M x = (M (toLp 2 (x, 0))).fst := rfl

@[simp] theorem amp_mul (A B : E →L[ℂ] E) : amp A * amp B = amp (A * B) :=
  ContinuousLinearMap.ext fun v => by simp

@[simp] theorem amp_add (A B : E →L[ℂ] E) : amp (A + B) = amp A + amp B :=
  ContinuousLinearMap.ext fun _ => rfl

@[simp] theorem amp_one : amp (1 : E →L[ℂ] E) = 1 :=
  ContinuousLinearMap.ext fun _ => rfl

/-- Ampliation preserves commutation. -/
theorem commute_amp {A B : E →L[ℂ] E} (h : Commute A B) : Commute (amp A) (amp B) := by
  unfold Commute SemiconjBy; rw [amp_mul, amp_mul, h.eq]

/-- Pointwise form of a commutation relation. -/
theorem commute_apply {P M : E →L[ℂ] E} (h : Commute P M) (x : E) : P (M x) = M (P x) :=
  congrArg (fun T : E →L[ℂ] E => T x) h.eq

/-- A Pauli dilation commutes with the ampliation of anything commuting with both entries. -/
theorem pauliDil_commute_amp {P Q M : E →L[ℂ] E} (hP : Commute P M) (hQ : Commute Q M) :
    Commute (pauliDil P Q) (amp M) := by
  unfold Commute SemiconjBy
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [mul_apply_eq_comp, amp_apply, pauliDil_apply, toLp_fst, toLp_snd,
    map_add, map_sub, commute_apply hP, commute_apply hQ]

theorem amp_commute_pauliDil {P Q M : E →L[ℂ] E} (hP : Commute M P) (hQ : Commute M Q) :
    Commute (amp M) (pauliDil P Q) :=
  (pauliDil_commute_amp hP.symm hQ.symm).symm

@[simp] theorem corner_add (M N : Sq E →L[ℂ] Sq E) : corner (M + N) = corner M + corner N :=
  ContinuousLinearMap.ext fun x => by simp

@[simp] theorem corner_sub (M N : Sq E →L[ℂ] Sq E) : corner (M - N) = corner M - corner N :=
  ContinuousLinearMap.ext fun x => by simp

@[simp] theorem corner_amp (A : E →L[ℂ] E) : corner (amp A) = A :=
  ContinuousLinearMap.ext fun x => by simp

@[simp] theorem corner_pauliDil (P Q : E →L[ℂ] E) : corner (pauliDil P Q) = P :=
  ContinuousLinearMap.ext fun x => by simp

@[simp] theorem corner_amp_mul (A : E →L[ℂ] E) (X : Sq E →L[ℂ] Sq E) :
    corner (amp A * X) = A * corner X :=
  ContinuousLinearMap.ext fun x => by simp

@[simp] theorem corner_mul_amp (X : Sq E →L[ℂ] Sq E) (A : E →L[ℂ] E) :
    corner (X * amp A) = corner X * A :=
  ContinuousLinearMap.ext fun x => by simp

/-! ### Norms -/

omit [InnerProductSpace ℂ E] in
theorem norm_toLp_inl (x : E) : ‖(toLp 2 (x, 0) : Sq E)‖ = ‖x‖ := by
  have h := prod_norm_sq_eq_of_L2 (toLp 2 (x, 0) : Sq E)
  simp only [toLp_fst, toLp_snd, norm_zero, zero_pow two_ne_zero, add_zero] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

omit [InnerProductSpace ℂ E] in
theorem norm_fst_le (v : Sq E) : ‖v.fst‖ ≤ ‖v‖ := by
  have h := prod_norm_sq_eq_of_L2 v
  have h2 : ‖v.fst‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem opNorm_inl₂_le : ‖(inl₂ : E →L[ℂ] Sq E)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by rw [inl₂_apply, norm_toLp_inl, one_mul]

theorem opNorm_fstL_le : ‖(WithLp.fstL 2 ℂ E E)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v

/-- Compression does not increase the operator norm. -/
theorem opNorm_corner_le (M : Sq E →L[ℂ] Sq E) : ‖corner M‖ ≤ ‖M‖ := by
  unfold corner
  calc ‖WithLp.fstL 2 ℂ E E ∘L M ∘L inl₂‖
      ≤ ‖WithLp.fstL 2 ℂ E E‖ * ‖M ∘L inl₂‖ := opNorm_comp_le _ _
    _ ≤ ‖WithLp.fstL 2 ℂ E E‖ * (‖M‖ * ‖(inl₂ : E →L[ℂ] Sq E)‖) := by
        gcongr; exact opNorm_comp_le _ _
    _ ≤ 1 * (‖M‖ * 1) :=
        mul_le_mul opNorm_fstL_le (mul_le_mul_of_nonneg_left opNorm_inl₂_le (opNorm_nonneg M))
          (by positivity) zero_le_one
    _ = ‖M‖ := by ring

/-! ### Self-adjointness (needs completeness, for adjoints) -/

variable [CompleteSpace E]

/-- Self-adjoint operators are symmetric. -/
theorem inner_map_left {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (x y : E) :
    ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  have h := adjoint_inner_left A y x
  rwa [isSelfAdjoint_iff'.mp hA] at h

theorem amp_isSelfAdjoint {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) : IsSelfAdjoint (amp A) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro v w
  simp only [coe_coe, amp_apply, prod_inner_apply, ofLp_fst, ofLp_snd]
  rw [inner_map_left hA, inner_map_left hA]

/-- A **dilation pair** of operators: self-adjoint, commuting, `P² + Q² = 1`. -/
structure IsDilPair (P Q : E →L[ℂ] E) : Prop where
  P_sa : IsSelfAdjoint P
  Q_sa : IsSelfAdjoint Q
  comm : P * Q = Q * P
  sq : P * P + Q * Q = 1

/-- The Pauli dilation of a dilation pair is an involution. -/
theorem IsDilPair.pauliDil_mul_self {P Q : E →L[ℂ] E} (h : IsDilPair P Q) :
    pauliDil P Q * pauliDil P Q = 1 := by
  have h1 : ∀ x y : E, P (P x + Q y) + Q (Q x - P y) = x := by
    intro x y
    have hx : (P * P) x + (Q * Q) x = x := by
      rw [← add_apply, h.sq, one_apply_eq_self]
    rw [map_add, map_sub, ← mul_apply_eq_comp P P x,
      ← mul_apply_eq_comp P Q y, ← mul_apply_eq_comp Q Q x,
      ← mul_apply_eq_comp Q P y, h.comm]
    calc (P * P) x + (Q * P) y + ((Q * Q) x - (Q * P) y) = (P * P) x + (Q * Q) x := by abel
      _ = x := hx
  have h2 : ∀ x y : E, Q (P x + Q y) - P (Q x - P y) = y := by
    intro x y
    have hy : (P * P) y + (Q * Q) y = y := by
      rw [← add_apply, h.sq, one_apply_eq_self]
    rw [map_add, map_sub, ← mul_apply_eq_comp Q P x,
      ← mul_apply_eq_comp Q Q y, ← mul_apply_eq_comp P Q x,
      ← mul_apply_eq_comp P P y, h.comm]
    calc (Q * P) x + (Q * Q) y - ((Q * P) x - (P * P) y) = (P * P) y + (Q * Q) y := by abel
      _ = y := hy
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [mul_apply_eq_comp, pauliDil_apply, toLp_fst, toLp_snd,
    one_apply_eq_self]
  rw [h1, h2]
  rfl

theorem IsDilPair.pauliDil_isSelfAdjoint {P Q : E →L[ℂ] E} (h : IsDilPair P Q) :
    IsSelfAdjoint (pauliDil P Q) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro v w
  simp only [coe_coe, pauliDil_apply, prod_inner_apply, ofLp_fst, ofLp_snd,
    inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
  rw [inner_map_left h.P_sa, inner_map_left h.Q_sa, inner_map_left h.Q_sa,
    inner_map_left h.P_sa]
  ring

protected theorem IsDilPair.amp {P Q : E →L[ℂ] E} (h : IsDilPair P Q) :
    IsDilPair (amp P) (amp Q) where
  P_sa := amp_isSelfAdjoint h.P_sa
  Q_sa := amp_isSelfAdjoint h.Q_sa
  comm := by rw [amp_mul, amp_mul, h.comm]
  sq := by rw [amp_mul, amp_mul, ← amp_add, h.sq, amp_one]

end Block

/-! ## The defect operator in the C*-algebra `E →L[ℂ] E` -/

section Defect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The defect operator `√(1 − A²)` (continuous functional calculus, Loewner order). -/
noncomputable def defect (A : E →L[ℂ] E) : E →L[ℂ] E := CFC.sqrt (1 - A * A)

theorem mul_self_le_one_of_norm_le_one {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hA1 : ‖A‖ ≤ 1) : A * A ≤ 1 := by
  have h0 : 0 ≤ A * A := by simpa [hA.star_eq] using star_mul_self_nonneg A
  have hn : ‖A * A‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := A)
    rw [hA.star_eq] at h
    rw [h]; nlinarith [norm_nonneg A]
  exact (CStarAlgebra.mem_Icc_iff_norm_le_one.mpr ⟨h0, hn⟩).2

theorem one_sub_mul_self_nonneg {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    0 ≤ 1 - A * A :=
  sub_nonneg.mpr (mul_self_le_one_of_norm_le_one hA hA1)

theorem defect_nonneg (A : E →L[ℂ] E) : 0 ≤ defect A := CFC.sqrt_nonneg _

theorem defect_isSelfAdjoint (A : E →L[ℂ] E) : IsSelfAdjoint (defect A) :=
  IsSelfAdjoint.of_nonneg (defect_nonneg A)

theorem defect_mul_self {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    defect A * defect A = 1 - A * A :=
  CFC.sqrt_mul_sqrt_self _ (one_sub_mul_self_nonneg hA hA1)

theorem mul_self_add_defect_mul_self {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    A * A + defect A * defect A = 1 := by
  rw [defect_mul_self hA hA1, add_sub_cancel]

/-- Defects commute with commutants. -/
theorem commute_defect {A B : E →L[ℂ] E} (h : Commute A B) : Commute (defect A) B := by
  have h1 : Commute (1 - A * A) B := (Commute.one_left B).sub_left (h.mul_left h)
  unfold defect
  rw [CFC.sqrt_eq_cfc]
  exact h1.cfc_nnreal _

theorem commute_defect_all {A B : E →L[ℂ] E} (h : Commute A B) :
    Commute (defect A) B ∧ Commute A (defect B) ∧ Commute (defect A) (defect B) :=
  ⟨commute_defect h, (commute_defect h.symm).symm,
    (commute_defect (commute_defect h).symm).symm⟩

theorem isDilPair_defect {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    IsDilPair A (defect A) where
  P_sa := hA
  Q_sa := defect_isSelfAdjoint A
  comm := (commute_defect (Commute.refl A)).symm.eq
  sq := mul_self_add_defect_mul_self hA hA1

/-- The Halmos dilation on `E ⊕₂ E`. -/
noncomputable def halmos (A : E →L[ℂ] E) : Sq E →L[ℂ] Sq E := pauliDil A (defect A)

theorem halmos_isSelfAdjoint {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    IsSelfAdjoint (halmos A) :=
  (isDilPair_defect hA hA1).pauliDil_isSelfAdjoint

theorem halmos_mul_self {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    halmos A * halmos A = 1 :=
  (isDilPair_defect hA hA1).pauliDil_mul_self

theorem corner_halmos (A : E →L[ℂ] E) : corner (halmos A) = A := corner_pauliDil _ _

end Defect

/-! ## Four ancillas -/

section FourAncilla

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The four-ancilla dilation space `E ⊗ (ℂ²)⊗⁴`, as an iterated Hilbert sum. -/
abbrev Sq4 (E : Type*) := Sq (Sq (Sq (Sq E)))

noncomputable def dil₁ (A : E →L[ℂ] E) : Sq4 E →L[ℂ] Sq4 E :=
  amp (amp (amp (pauliDil A (defect A))))

noncomputable def dil₂ (A : E →L[ℂ] E) : Sq4 E →L[ℂ] Sq4 E :=
  amp (amp (pauliDil (amp A) (amp (defect A))))

noncomputable def dil₃ (B : E →L[ℂ] E) : Sq4 E →L[ℂ] Sq4 E :=
  amp (pauliDil (amp (amp B)) (amp (amp (defect B))))

noncomputable def dil₄ (B : E →L[ℂ] E) : Sq4 E →L[ℂ] Sq4 E :=
  pauliDil (amp (amp (amp B))) (amp (amp (amp (defect B))))

/-- Four-fold compression `Sq4 E → E`. -/
noncomputable def compress4 (M : Sq4 E →L[ℂ] Sq4 E) : E →L[ℂ] E :=
  corner (corner (corner (corner M)))

theorem dil₁_isSelfAdjoint {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    IsSelfAdjoint (dil₁ A) :=
  amp_isSelfAdjoint (amp_isSelfAdjoint (amp_isSelfAdjoint
    (isDilPair_defect hA hA1).pauliDil_isSelfAdjoint))

theorem dil₂_isSelfAdjoint {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    IsSelfAdjoint (dil₂ A) :=
  amp_isSelfAdjoint (amp_isSelfAdjoint (isDilPair_defect hA hA1).amp.pauliDil_isSelfAdjoint)

theorem dil₃_isSelfAdjoint {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) (hB1 : ‖B‖ ≤ 1) :
    IsSelfAdjoint (dil₃ B) :=
  amp_isSelfAdjoint (isDilPair_defect hB hB1).amp.amp.pauliDil_isSelfAdjoint

theorem dil₄_isSelfAdjoint {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) (hB1 : ‖B‖ ≤ 1) :
    IsSelfAdjoint (dil₄ B) :=
  (isDilPair_defect hB hB1).amp.amp.amp.pauliDil_isSelfAdjoint

theorem dil₁_mul_self {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    dil₁ A * dil₁ A = 1 := by
  unfold dil₁
  rw [amp_mul, amp_mul, amp_mul, (isDilPair_defect hA hA1).pauliDil_mul_self, amp_one, amp_one,
    amp_one]

theorem dil₂_mul_self {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA1 : ‖A‖ ≤ 1) :
    dil₂ A * dil₂ A = 1 := by
  unfold dil₂
  rw [amp_mul, amp_mul, (isDilPair_defect hA hA1).amp.pauliDil_mul_self, amp_one, amp_one]

theorem dil₃_mul_self {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) (hB1 : ‖B‖ ≤ 1) :
    dil₃ B * dil₃ B = 1 := by
  unfold dil₃
  rw [amp_mul, (isDilPair_defect hB hB1).amp.amp.pauliDil_mul_self, amp_one]

theorem dil₄_mul_self {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) (hB1 : ‖B‖ ≤ 1) :
    dil₄ B * dil₄ B = 1 := by
  unfold dil₄
  rw [(isDilPair_defect hB hB1).amp.amp.amp.pauliDil_mul_self]

theorem dil₁_commute_dil₂ {A A' : E →L[ℂ] E} (h : Commute A A') :
    Commute (dil₁ A) (dil₂ A') := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₁ dil₂
  exact commute_amp (commute_amp (amp_commute_pauliDil (pauliDil_commute_amp h h1)
    (pauliDil_commute_amp h2 h3)))

theorem dil₁_commute_dil₃ {A B : E →L[ℂ] E} (h : Commute A B) :
    Commute (dil₁ A) (dil₃ B) := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₁ dil₃
  exact commute_amp (amp_commute_pauliDil (commute_amp (pauliDil_commute_amp h h1))
    (commute_amp (pauliDil_commute_amp h2 h3)))

theorem dil₁_commute_dil₄ {A B : E →L[ℂ] E} (h : Commute A B) :
    Commute (dil₁ A) (dil₄ B) := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₁ dil₄
  exact amp_commute_pauliDil (commute_amp (commute_amp (pauliDil_commute_amp h h1)))
    (commute_amp (commute_amp (pauliDil_commute_amp h2 h3)))

theorem dil₂_commute_dil₃ {A B : E →L[ℂ] E} (h : Commute A B) :
    Commute (dil₂ A) (dil₃ B) := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₂ dil₃
  exact commute_amp (amp_commute_pauliDil
    (pauliDil_commute_amp (commute_amp h) (commute_amp h1))
    (pauliDil_commute_amp (commute_amp h2) (commute_amp h3)))

theorem dil₂_commute_dil₄ {A B : E →L[ℂ] E} (h : Commute A B) :
    Commute (dil₂ A) (dil₄ B) := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₂ dil₄
  exact amp_commute_pauliDil
    (commute_amp (pauliDil_commute_amp (commute_amp h) (commute_amp h1)))
    (commute_amp (pauliDil_commute_amp (commute_amp h2) (commute_amp h3)))

theorem dil₃_commute_dil₄ {B B' : E →L[ℂ] E} (h : Commute B B') :
    Commute (dil₃ B) (dil₄ B') := by
  obtain ⟨h1, h2, h3⟩ := commute_defect_all h
  unfold dil₃ dil₄
  exact amp_commute_pauliDil
    (pauliDil_commute_amp (commute_amp (commute_amp h)) (commute_amp (commute_amp h1)))
    (pauliDil_commute_amp (commute_amp (commute_amp h2)) (commute_amp (commute_amp h3)))

omit [CompleteSpace E] in
@[simp] theorem compress4_add (M N : Sq4 E →L[ℂ] Sq4 E) :
    compress4 (M + N) = compress4 M + compress4 N := by
  simp [compress4]

omit [CompleteSpace E] in
@[simp] theorem compress4_sub (M N : Sq4 E →L[ℂ] Sq4 E) :
    compress4 (M - N) = compress4 M - compress4 N := by
  simp [compress4]

theorem compress4_dil₁_mul_dil₃ (A B : E →L[ℂ] E) : compress4 (dil₁ A * dil₃ B) = A * B := by
  simp [compress4, dil₁, dil₃]

theorem compress4_dil₁_mul_dil₄ (A B : E →L[ℂ] E) : compress4 (dil₁ A * dil₄ B) = A * B := by
  simp [compress4, dil₁, dil₄]

theorem compress4_dil₂_mul_dil₃ (A B : E →L[ℂ] E) : compress4 (dil₂ A * dil₃ B) = A * B := by
  simp [compress4, dil₂, dil₃]

theorem compress4_dil₂_mul_dil₄ (A B : E →L[ℂ] E) : compress4 (dil₂ A * dil₄ B) = A * B := by
  simp [compress4, dil₂, dil₄]

omit [CompleteSpace E] in
theorem opNorm_compress4_le (M : Sq4 E →L[ℂ] Sq4 E) : ‖compress4 M‖ ≤ ‖M‖ :=
  (opNorm_corner_le _).trans ((opNorm_corner_le _).trans
    ((opNorm_corner_le _).trans (opNorm_corner_le _)))

end FourAncilla

/-! ## The transfer on a Hilbert space -/

section Transfer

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

/-- The dilated quadruple is a Mathlib `IsCHSHTuple`. -/
theorem IsCHSHContractionTuple.dil {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    IsCHSHTuple (dil₁ A₀) (dil₂ A₁) (dil₃ B₀) (dil₄ B₁) where
  A₀_inv := by rw [sq, dil₁_mul_self h.A₀_sa h.A₀_norm]
  A₁_inv := by rw [sq, dil₂_mul_self h.A₁_sa h.A₁_norm]
  B₀_inv := by rw [sq, dil₃_mul_self h.B₀_sa h.B₀_norm]
  B₁_inv := by rw [sq, dil₄_mul_self h.B₁_sa h.B₁_norm]
  A₀_sa := (dil₁_isSelfAdjoint h.A₀_sa h.A₀_norm).star_eq
  A₁_sa := (dil₂_isSelfAdjoint h.A₁_sa h.A₁_norm).star_eq
  B₀_sa := (dil₃_isSelfAdjoint h.B₀_sa h.B₀_norm).star_eq
  B₁_sa := (dil₄_isSelfAdjoint h.B₁_sa h.B₁_norm).star_eq
  A₀B₀_commutes := (dil₁_commute_dil₃ h.A₀B₀_commutes).eq
  A₀B₁_commutes := (dil₁_commute_dil₄ h.A₀B₁_commutes).eq
  A₁B₀_commutes := (dil₂_commute_dil₃ h.A₁B₀_commutes).eq
  A₁B₁_commutes := (dil₂_commute_dil₄ h.A₁B₁_commutes).eq

theorem compress4_chsh (A₀ A₁ B₀ B₁ : E →L[ℂ] E) :
    compress4 (dil₁ A₀ * dil₃ B₀ + dil₁ A₀ * dil₄ B₁ + dil₂ A₁ * dil₃ B₀ - dil₂ A₁ * dil₄ B₁)
      = A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ := by
  rw [compress4_sub, compress4_add, compress4_add, compress4_dil₁_mul_dil₃,
    compress4_dil₁_mul_dil₄, compress4_dil₂_mul_dil₃, compress4_dil₂_mul_dil₄]

/-- The transfer inequality `‖T‖ ≤ ‖T̃‖` on a Hilbert space (no hypothesis on the operators). -/
theorem chsh_norm_le_chsh_dil_norm (A₀ A₁ B₀ B₁ : E →L[ℂ] E) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖
      ≤ ‖dil₁ A₀ * dil₃ B₀ + dil₁ A₀ * dil₄ B₁ + dil₂ A₁ * dil₃ B₀ - dil₂ A₁ * dil₄ B₁‖ := by
  rw [← compress4_chsh]; exact opNorm_compress4_le _

/-- **Tsirelson's bound for contractions on a Hilbert space, by the involution route.** -/
theorem chsh_norm_le_of_contractions {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 * Real.sqrt 2 :=
  (chsh_norm_le_chsh_dil_norm A₀ A₁ B₀ B₁).trans (chsh_norm_le h.dil)

/-- **The classical bound for contractions on a Hilbert space** under a commuting party. -/
theorem chsh_norm_le_two_of_contractions_of_comm {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖ ≤ 2 := by
  refine (chsh_norm_le_chsh_dil_norm A₀ A₁ B₀ B₁).trans (chsh_norm_le_two_of_comm h.dil ?_)
  rcases hcomm with hA | hB
  · exact Or.inl (dil₁_commute_dil₂ hA).eq
  · exact Or.inr (dil₃_commute_dil₄ hB).eq

/-- **Necessity of noncommutativity for contractions on a Hilbert space.** -/
theorem noncomm_of_chsh_norm_gt_two_of_contractions {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (h : IsCHSHContractionTuple A₀ A₁ B₀ B₁)
    (hgt : 2 < ‖A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁‖) :
    A₀ * A₁ ≠ A₁ * A₀ ∧ B₀ * B₁ ≠ B₁ * B₀ := by
  constructor
  · intro hA
    exact absurd (chsh_norm_le_two_of_contractions_of_comm h (Or.inl hA)) (not_le.mpr hgt)
  · intro hB
    exact absurd (chsh_norm_le_two_of_contractions_of_comm h (Or.inr hB)) (not_le.mpr hgt)

end Transfer

end TsirelsonContractions.Hilbert
