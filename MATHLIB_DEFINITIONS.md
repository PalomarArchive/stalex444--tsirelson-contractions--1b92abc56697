# Mathlib definitions used by the compared statements

The compared statements of `Challenge.lean` rest, beyond the three structures of this entry
(`IsCHSHContractionTuple` for matrices, `IsDensityMatrix`, `Hilbert.IsCHSHContractionTuple` for
bounded operators — copied verbatim into `Challenge.lean` between `-- verbatim:` markers and
checked byte for byte by `scripts/check_challenge_definitions.py`), on the following Mathlib
declarations, at the pinned revision `065356127b1dc0016f66b7283ce0ce2c4055aa55` (toolchain
`leanprover/lean4:v4.35.0-rc2`). Each excerpt below is quoted verbatim from the pinned source
with its path, line range and permalink; every excerpt was compared byte for byte against the
labelled line range of `raw.githubusercontent.com` at that revision on 2026-10-28 (all 30
identical, after three labels and their anchors were corrected the same day), and the 14 file
permalinks answered HTTP 200 that day (the line anchors are checked by the byte comparison, not
by HTTP). `DefinitionAudit.lean` (a default build target, Mathlib only, not compared) records, as
kernel-checked theorems, the facts about these definitions that the informal account relies on;
the audit theorem for each excerpt is named after it. The Mathlib source is Apache-2.0, copyright
the Mathlib authors.

Notation: `P` abbreviates `https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/`.

## 1. The ℓ²-operator norm on matrices (statements 1–5)

The matrix statements take the norm under `open scoped Matrix.Norms.L2Operator`: the operator
norm of the matrix acting on `EuclideanSpace ℂ n`, transported through `Matrix.toEuclideanCLM`.
The instances are scoped, so the Challenge opens the scope explicitly.

`Mathlib/Analysis/CStarAlgebra/Matrix.lean`, lines 23–25 —
[P`Mathlib/Analysis/CStarAlgebra/Matrix.lean#L23-L25`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/CStarAlgebra/Matrix.lean#L23-L25):

```lean
* `Matrix.instNormedRingL2Op`: the (necessarily unique) normed ring structure on `Matrix n n 𝕜`
  which ensure it is a `CStarRing` in `Matrix.instCStarRing`. This is a scoped instance in the
  namespace `Matrix.Norms.L2Operator` in order to avoid choosing a global norm for `Matrix`.
```

`Mathlib/Analysis/CStarAlgebra/Matrix.lean`, lines 98–108 (`Matrix.toEuclideanCLM`) —
[P`Mathlib/Analysis/CStarAlgebra/Matrix.lean#L98-L108`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/CStarAlgebra/Matrix.lean#L98-L108):

```lean
/-- The natural star algebra equivalence between matrices and continuous linear endomorphisms
of Euclidean space induced by the orthonormal basis `EuclideanSpace.basisFun`.

This is a more-bundled version of `Matrix.toEuclideanLin`, for the special case of square matrices,
followed by a more-bundled version of `LinearMap.toContinuousLinearMap`. -/
def toEuclideanCLM :
    Matrix n n 𝕜 ≃⋆ₐ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
  toMatrixOrthonormal (EuclideanSpace.basisFun n 𝕜) |>.symm.trans <|
    { toContinuousLinearMap with
      map_mul' := fun _ _ ↦ rfl
      map_star' := adjoint_toContinuousLinearMap }
```

`Mathlib/Analysis/CStarAlgebra/Matrix.lean`, lines 189–199 (the normed-group instance and
`Matrix.l2_opNorm_def`) —
[P`Mathlib/Analysis/CStarAlgebra/Matrix.lean#L189-L199`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/CStarAlgebra/Matrix.lean#L189-L199):

```lean
/-- The norm structure on `Matrix m n 𝕜` arising from the operator norm given by the identification
with (continuous) linear maps of `EuclideanSpace`. -/
@[instance_reducible]
def instL2OpNormedAddCommGroup : NormedAddCommGroup (Matrix m n 𝕜) where
  norm := l2OpNormedAddCommGroupAux.norm
  dist_eq := l2OpNormedAddCommGroupAux.dist_eq

scoped[Matrix.Norms.L2Operator] attribute [instance] Matrix.instL2OpNormedAddCommGroup

lemma l2_opNorm_def (A : Matrix m n 𝕜) :
    ‖A‖ = ‖(toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans toContinuousLinearMap A‖ := rfl
```

`Mathlib/Analysis/CStarAlgebra/Matrix.lean`, lines 242–243 —
[P`Mathlib/Analysis/CStarAlgebra/Matrix.lean#L242-L243`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/CStarAlgebra/Matrix.lean#L242-L243):

```lean
lemma l2_opNorm_toEuclideanCLM (A : Matrix n n 𝕜) :
    ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) A‖ = ‖A‖ := rfl
```

`Mathlib/Analysis/CStarAlgebra/Matrix.lean`, lines 275–285 (the normed-ring instance and
`Matrix.cstar_norm_def`) —
[P`Mathlib/Analysis/CStarAlgebra/Matrix.lean#L275-L285`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/CStarAlgebra/Matrix.lean#L275-L285):

```lean
/-- The normed ring structure on `Matrix n n 𝕜` arising from the operator norm given by the
identification with (continuous) linear endomorphisms of `EuclideanSpace 𝕜 n`. -/
@[instance_reducible]
def instL2OpNormedRing : NormedRing (Matrix n n 𝕜) where
  dist_eq := l2OpNormedRingAux.dist_eq
  norm_mul_le := l2OpNormedRingAux.norm_mul_le

scoped[Matrix.Norms.L2Operator] attribute [instance] Matrix.instL2OpNormedRing

/-- This is the same as `Matrix.l2_opNorm_def`, but with a more bundled RHS for square matrices. -/
lemma cstar_norm_def (A : Matrix n n 𝕜) : ‖A‖ = ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) A‖ := rfl
```

`Mathlib/Analysis/CStarAlgebra/Matrix.lean`, lines 299–310 (the C\*-structure) —
[P`Mathlib/Analysis/CStarAlgebra/Matrix.lean#L299-L310`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/CStarAlgebra/Matrix.lean#L299-L310):

```lean
/-- The operator norm on `Matrix n n 𝕜` given by the identification with (continuous) linear
endomorphisms of `EuclideanSpace 𝕜 n` makes it into a `L2OpRing`. -/
lemma instCStarRing : CStarRing (Matrix n n 𝕜) where
  norm_mul_self_le M := le_of_eq <| Eq.symm <| l2_opNorm_conjTranspose_mul_self M

scoped[Matrix.Norms.L2Operator] attribute [instance] Matrix.instCStarRing

/-- The matrices `Matrix n n ℂ` with the L2 operator norm form a `CStarAlgebra`. -/
@[instance_reducible] noncomputable def instCStarAlgebra {n : Type*} [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

scoped[Matrix.Norms.L2Operator] attribute [instance] Matrix.instCStarAlgebra
```

The vector norm on `EuclideanSpace ℂ n` — `Mathlib/Analysis/InnerProductSpace/PiL2.lean`,
lines 112–115 and 148–150 —
[P`Mathlib/Analysis/InnerProductSpace/PiL2.lean#L112-L115`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L112-L115),
[P`Mathlib/Analysis/InnerProductSpace/PiL2.lean#L148-L150`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L148-L150):

```lean
analogous to `![x, y, ...]` notation. -/
@[wikidata Q17295]
abbrev EuclideanSpace (𝕜 : Type*) (n : Type*) : Type _ :=
  PiLp 2 fun _ : n => 𝕜
```

```lean
theorem EuclideanSpace.norm_eq {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (x : EuclideanSpace 𝕜 n) : ‖x‖ = √(∑ i, ‖x i‖ ^ 2) := by
  simpa only [Real.coe_sqrt, NNReal.coe_sum] using! congr_arg ((↑) : ℝ≥0 → ℝ) x.nnnorm_eq
```

Audit: `matrix_norm_eq_toEuclideanCLM`, `matrix_norm_le_one_iff`, `euclideanSpace_norm_eq`,
`matrix_norm_conjTranspose_mul_self`.

## 2. Self-adjointness (all contraction tuples)

`Mathlib/Algebra/Star/SelfAdjoint.lean`, lines 49–51 —
[P`Mathlib/Algebra/Star/SelfAdjoint.lean#L49-L51`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Algebra/Star/SelfAdjoint.lean#L49-L51):

```lean
/-- An element is self-adjoint if it is equal to its star. -/
def IsSelfAdjoint [Star R] (x : R) : Prop :=
  star x = x
```

On matrices `star` is the conjugate transpose, so `IsSelfAdjoint A` is `Aᴴ = A`, Mathlib's
`Matrix.IsHermitian` — `Mathlib/LinearAlgebra/Matrix/Hermitian.lean`, lines 42–44 and 51–52 —
[P`Mathlib/LinearAlgebra/Matrix/Hermitian.lean#L42-L44`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/LinearAlgebra/Matrix/Hermitian.lean#L42-L44),
[P`Mathlib/LinearAlgebra/Matrix/Hermitian.lean#L51-L52`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/LinearAlgebra/Matrix/Hermitian.lean#L51-L52):

```lean
/-- A matrix is Hermitian if it is equal to its conjugate transpose. On the reals, this definition
captures symmetric matrices. -/
def IsHermitian (A : Matrix n n α) : Prop := Aᴴ = A
```

```lean
theorem isHermitian_iff_isSelfAdjoint {A : Matrix n n α} :
    A.IsHermitian ↔ IsSelfAdjoint A := Iff.rfl
```

On `E →L[ℂ] E` (`E` complete) `star` is the adjoint — see §5.

Audit: `isSelfAdjoint_iff_star_eq`, `matrix_isSelfAdjoint_iff_conjTranspose`,
`matrix_isHermitian_iff_isSelfAdjoint`, `clm_isSelfAdjoint_iff_adjoint_eq`.

## 3. Density matrices: `Matrix.PosSemidef`, `ComplexOrder`, `MatrixOrder`, `Matrix.trace` (statements 4–5)

`IsDensityMatrix ρ` is `ρ.PosSemidef ∧ ρ.trace = 1`, read under `open scoped MatrixOrder
ComplexOrder`.

`Mathlib/LinearAlgebra/Matrix/PosDef.lean`, lines 60–63 —
[P`Mathlib/LinearAlgebra/Matrix/PosDef.lean#L60-L63`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L60-L63):

```lean
/-- A matrix `M : Matrix n n R` is positive semidefinite if it is Hermitian and `xᴴ * M * x` is
nonnegative for all `x` of finite support. -/
def PosSemidef (M : Matrix n n R) : Prop :=
  M.IsHermitian ∧ ∀ x : n →₀ R, 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj
```

The order `0 ≤ ·` on `R = ℂ` is the scoped `ComplexOrder` —
`Mathlib/Analysis/Complex/Order.lean`, lines 35–53, 57–58 and 63–64 —
[P`Mathlib/Analysis/Complex/Order.lean#L35-L53`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Complex/Order.lean#L35-L53),
[P`Mathlib/Analysis/Complex/Order.lean#L57-L58`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Complex/Order.lean#L57-L58),
[P`Mathlib/Analysis/Complex/Order.lean#L63-L64`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Complex/Order.lean#L63-L64):

```lean
/-- We put a partial order on ℂ so that `z ≤ w` exactly if `w - z` is real and nonnegative.
Complex numbers with different imaginary parts are incomparable.
-/
@[instance_reducible]
protected def partialOrder : PartialOrder ℂ where
  le z w := z.re ≤ w.re ∧ z.im = w.im
  lt z w := z.re < w.re ∧ z.im = w.im
  lt_iff_le_not_ge z w := by
    rw [lt_iff_le_not_ge]
    tauto
  le_refl _ := ⟨le_rfl, rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := ext (h₁.1.antisymm h₂.1) h₁.2

namespace _root_.ComplexOrder

scoped[ComplexOrder] attribute [instance] Complex.partialOrder

end _root_.ComplexOrder
```

```lean
theorem le_def {z w : ℂ} : z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im :=
  Iff.rfl
```

```lean
theorem nonneg_iff {z : ℂ} : 0 ≤ z ↔ 0 ≤ z.re ∧ 0 = z.im :=
  le_def
```

The Loewner order on matrices, scoped `MatrixOrder`, under which `PosSemidef` is `0 ≤ ·` —
`Mathlib/Analysis/Matrix/Order.lean`, lines 46–60 and 76–82 —
[P`Mathlib/Analysis/Matrix/Order.lean#L46-L60`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Matrix/Order.lean#L46-L60),
[P`Mathlib/Analysis/Matrix/Order.lean#L76-L82`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Matrix/Order.lean#L76-L82):

```lean
/-- The preorder on matrices given by `A ≤ B := (B - A).PosSemidef`. -/
abbrev instPreOrder : Preorder (Matrix n n 𝕜) where
  le A B := (B - A).PosSemidef
  le_refl A := sub_self A ▸ PosSemidef.zero
  le_trans A B C h₁ h₂ := sub_add_sub_cancel C B A ▸ h₂.add h₁

scoped[MatrixOrder] attribute [instance] Matrix.instPreOrder

open MatrixOrder

lemma le_iff {A B : Matrix n n 𝕜} : A ≤ B ↔ (B - A).PosSemidef := Iff.rfl

lemma nonneg_iff_posSemidef {A : Matrix n n 𝕜} : 0 ≤ A ↔ A.PosSemidef := by rw [le_iff, sub_zero]

protected alias ⟨LE.le.posSemidef, PosSemidef.nonneg⟩ := nonneg_iff_posSemidef
```

```lean
/-- The partial order on matrices given by `A ≤ B := (B - A).PosSemidef`. -/
abbrev instPartialOrder : PartialOrder (Matrix n n 𝕜) where
  le_antisymm A B h₁ h₂ := by
    simpa [sub_eq_zero, eq_comm] using le_antisymm_aux h₁
     (by simpa only [← neg_sub B, le_iff] using h₂)

scoped[MatrixOrder] attribute [instance] Matrix.instPartialOrder
```

The trace — `Mathlib/LinearAlgebra/Matrix/Trace.lean`, lines 41–46 —
[P`Mathlib/LinearAlgebra/Matrix/Trace.lean#L41-L46`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/LinearAlgebra/Matrix/Trace.lean#L41-L46):

```lean
/-- The trace of a square matrix. For more bundled versions, see:
* `Matrix.traceAddMonoidHom`
* `Matrix.traceLinearMap`
-/
def trace (A : Matrix n n R) : R :=
  ∑ i, diag A i
```

Audit: `posSemidef_iff`, `posSemidef_isHermitian`, `posSemidef_iff_nonneg`, `complex_le_def`,
`complex_nonneg_iff`, `trace_eq_sum_diag`.

## 4. The operator norm on `E →L[ℂ] E` (statements 6–9)

`Mathlib/Analysis/Normed/Operator/Basic.lean`, lines 170–178, 234–235 and 250–252 —
[P`Mathlib/Analysis/Normed/Operator/Basic.lean#L170-L178`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Normed/Operator/Basic.lean#L170-L178),
[P`Mathlib/Analysis/Normed/Operator/Basic.lean#L234-L235`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Normed/Operator/Basic.lean#L234-L235),
[P`Mathlib/Analysis/Normed/Operator/Basic.lean#L250-L252`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Normed/Operator/Basic.lean#L250-L252):

```lean
/-- The operator norm of a continuous linear map is the inf of all its bounds. -/
def opNorm (f : E →SL[σ₁₂] F) :=
  sInf { c | 0 ≤ c ∧ ∀ x, ‖f x‖ ≤ c * ‖x‖ }

instance hasOpNorm : Norm (E →SL[σ₁₂] F) :=
  ⟨opNorm⟩

theorem norm_def (f : E →SL[σ₁₂] F) : ‖f‖ = sInf { c | 0 ≤ c ∧ ∀ x, ‖f x‖ ≤ c * ‖x‖ } :=
  rfl
```

```lean
/-- The fundamental property of the operator norm: `‖f x‖ ≤ ‖f‖ * ‖x‖`. -/
theorem le_opNorm : ‖f x‖ ≤ ‖f‖ * ‖x‖ := (isLeast_opNorm f).1.2 x
```

```lean
theorem opNorm_le_iff {f : E →SL[σ₁₂] F} {M : ℝ} (hMp : 0 ≤ M) :
    ‖f‖ ≤ M ↔ ∀ x, ‖f x‖ ≤ M * ‖x‖ :=
  ⟨f.le_of_opNorm_le, opNorm_le_bound f hMp⟩
```

Audit: `clm_norm_def`, `clm_le_opNorm`, `clm_norm_le_one_iff`.

## 5. The adjoint and the star structure on `E →L[ℂ] E` (statements 6–8)

`Mathlib/Analysis/InnerProductSpace/Adjoint.lean`, lines 111–116, 258–260 and 274–279 —
[P`Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L111-L116`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L111-L116),
[P`Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L258-L260`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L258-L260),
[P`Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L274-L279`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L274-L279):

```lean
/-- The adjoint of a bounded operator `A` from a Hilbert space `E` to another Hilbert space `F`,
  denoted as `A†`. -/
@[wikidata Q1509647]
def adjoint : (E →L[𝕜] F) ≃ₗᵢ⋆[𝕜] F →L[𝕜] E :=
  LinearIsometryEquiv.ofSurjective { adjointAux with norm_map' := adjointAux_norm } fun A =>
    ⟨adjointAux A, adjointAux_adjointAux A⟩
```

```lean
/-- `E →L[𝕜] E` is a star algebra with the adjoint as the star operation. -/
instance : Star (E →L[𝕜] E) :=
  ⟨adjoint⟩
```

```lean
theorem star_eq_adjoint (A : E →L[𝕜] E) : star A = A† :=
  rfl

/-- A continuous linear operator is self-adjoint iff it is equal to its adjoint. -/
theorem isSelfAdjoint_iff' {A : E →L[𝕜] E} : IsSelfAdjoint A ↔ A† = A :=
  Iff.rfl
```

The section requires `[CompleteSpace E]` (the adjoint is constructed through the Riesz
representation), which is why statements 6–8 assume completeness.

Audit: `clm_star_eq_adjoint`, `clm_isSelfAdjoint_iff_adjoint_eq`, `clm_adjoint_inner_left`.

## 6. The Hilbert sum `WithLp 2 (E × E)` (the Hilbert-space proofs; not in a compared statement)

`Mathlib/Analysis/Normed/Lp/WithLp.lean`, lines 47–54 —
[P`Mathlib/Analysis/Normed/Lp/WithLp.lean#L47-L54`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Normed/Lp/WithLp.lean#L47-L54):

```lean
/-- A type synonym for the given `V`, associated with the L`p` norm. Note that by default this just
forgets the norm structure on `V`; it is up to downstream users to implement the L`p` norm (for
instance, on `Prod` and finite `Pi` types). -/
structure WithLp (p : ℝ≥0∞) (V : Type*) where
  /-- Converts an element of `V` to an element of `WithLp p V`. -/
  toLp (p) ::
  /-- Converts an element of `WithLp p V` to an element of `V`. -/
  ofLp : V
```

`Mathlib/Analysis/Normed/Lp/ProdLp.lean`, lines 720–724, 804–805 and 815 —
[P`Mathlib/Analysis/Normed/Lp/ProdLp.lean#L720-L724`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Normed/Lp/ProdLp.lean#L720-L724),
[P`Mathlib/Analysis/Normed/Lp/ProdLp.lean#L804-L805`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Normed/Lp/ProdLp.lean#L804-L805),
[P`Mathlib/Analysis/Normed/Lp/ProdLp.lean#L815`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Normed/Lp/ProdLp.lean#L815):

```lean
/-- normed group instance on the product of two normed groups, using the `L^p` norm. -/
instance instProdNormedAddCommGroup [NormedAddCommGroup α] [NormedAddCommGroup β] :
    NormedAddCommGroup (WithLp p (α × β)) :=
  { instProdSeminormedAddCommGroup p α β with
    eq_of_dist_eq_zero := eq_of_dist_eq_zero }
```

```lean
theorem prod_norm_eq_of_L2 (x : WithLp 2 (α × β)) :
    ‖x‖ = √(‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by
```

```lean
theorem prod_norm_sq_eq_of_L2 (x : WithLp 2 (α × β)) : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
```

`Mathlib/Analysis/InnerProductSpace/ProdL2.lean`, lines 32–48 —
[P`Mathlib/Analysis/InnerProductSpace/ProdL2.lean#L32-L48`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/InnerProductSpace/ProdL2.lean#L32-L48):

```lean
noncomputable instance instProdInnerProductSpace :
    InnerProductSpace 𝕜 (WithLp 2 (E × F)) where
  inner x y := ⟪x.fst, y.fst⟫_𝕜 + ⟪x.snd, y.snd⟫_𝕜
  norm_sq_eq_re_inner x := by
    simp [prod_norm_sq_eq_of_L2]
  conj_inner_symm x y := by
    simp
  add_left x y z := by
    simp only [add_fst, add_snd, inner_add_left]
    ring
  smul_left x y r := by
    simp only [smul_fst, inner_smul_left, smul_snd]
    ring

@[simp]
theorem prod_inner_apply (x y : WithLp 2 (E × F)) :
    ⟪x, y⟫_𝕜 = ⟪(ofLp x).fst, (ofLp y).fst⟫_𝕜 + ⟪(ofLp x).snd, (ofLp y).snd⟫_𝕜 := rfl
```

Audit: `withLp_norm_sq`, `withLp_norm_inl`, `withLp_inner`.

## 7. Mathlib's `IsCHSHTuple` (the model of the contraction tuples)

The compared statements do not mention `IsCHSHTuple`; the contraction tuples of this entry are
its relaxation (involution relations replaced by norm bounds), and the proofs dilate a
contraction tuple to a Mathlib `IsCHSHTuple`.

`Mathlib/Algebra/Star/CHSH.lean`, lines 82–100 —
[P`Mathlib/Algebra/Star/CHSH.lean#L82-L100`](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Algebra/Star/CHSH.lean#L82-L100):

```lean
/-- A CHSH tuple in a \*-monoid consists of 4 self-adjoint involutions `A₀ A₁ B₀ B₁` such that
the `Aᵢ` commute with the `Bⱼ`.

The physical interpretation is that `A₀` and `A₁` are a pair of Boolean observables which
are spacelike separated from another pair `B₀` and `B₁` of Boolean observables.
-/
structure IsCHSHTuple {R} [Monoid R] [StarMul R] (A₀ A₁ B₀ B₁ : R) : Prop where
  A₀_inv : A₀ ^ 2 = 1
  A₁_inv : A₁ ^ 2 = 1
  B₀_inv : B₀ ^ 2 = 1
  B₁_inv : B₁ ^ 2 = 1
  A₀_sa : star A₀ = A₀
  A₁_sa : star A₁ = A₁
  B₀_sa : star B₀ = B₀
  B₁_sa : star B₁ = B₁
  A₀B₀_commutes : A₀ * B₀ = B₀ * A₀
  A₀B₁_commutes : A₀ * B₁ = B₁ * A₀
  A₁B₀_commutes : A₁ * B₀ = B₀ * A₁
  A₁B₁_commutes : A₁ * B₁ = B₁ * A₁
```

Audit: `isCHSHTuple_iff`.
