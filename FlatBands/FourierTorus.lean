import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Fourier Sobolev space on the standard torus

Adapted from PeriodicEigen/FourierTorus.lean in the workspace project
periodic-coefficient-Nonexistence-of-L2-global-eigenfunction.

We transport torus Fourier coefficients to weighted square-summable sequences,
give the resulting space its Hilbert structure, and prove that synthesis into
torus L² is compact by finite-mode truncation. The weight uses the supremum
norm on the integer coordinate vectors.
-/

noncomputable section
open scoped ENNReal MeasureTheory ComplexOrder ComplexConjugate InnerProductSpace lp BigOperators Topology
open MeasureTheory Complex Filter
open UnitAddTorus

-- The normalized Haar measure on the circle, matching the file-local instance used by
-- `AddCircleMulti` for `mFourierBasis` (the global `volume` on `AddCircle` is a different,
-- non-normalized Haar measure, so `L²(Tⁿ)` would not unify with the basis' codomain otherwise).
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace FlatBands

namespace FourierTorus

/-- The standard torus `(ℝ/ℤ)ⁿ`. -/
abbrev T (n : ℕ) : Type := UnitAddTorus (Fin n)

/-- The complex `L²` space on the torus (normalized Haar measure). -/
abbrev L2T (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (T n))

/-- The Fourier coefficient space `ℓ²(ℤⁿ, ℂ)`. -/
abbrev Coeff (n : ℕ) : Type := ℓ²(Fin n → ℤ, ℂ)

/-- The Fourier representation `L²(Tⁿ) ≃ₗᵢ[ℂ] ℓ²(ℤⁿ, ℂ)` of `mFourierBasis`. -/
noncomputable def fourierRepr (n : ℕ) : L2T n ≃ₗᵢ[ℂ] Coeff n := by
  -- `L2T n` and `Coeff n` are (up to the subtype coercions) the domain and codomain of
  -- `mFourierBasis.repr`.
  exact (mFourierBasis (d := Fin n)).repr

/-- The Sobolev weight `1 + |k|²` for the mode `k : ℤⁿ`. -/
def weight (n : ℕ) (k : Fin n → ℤ) : ℝ := 1 + (‖k‖ : ℝ) ^ 2

/-- `H¹(Tⁿ)` by the Fourier characterization: an element is an `ℓ²(ℤⁿ, ℂ)` coefficient sequence
  whose weighted norm `Σ_k (1+|k|²)|c k|²` is finite. The inner product is the weighted one
  `⟪c, d⟫ = Σ_k (1+|k|²) c k ‾d k`. -/
@[ext]
structure H1Torus (n : ℕ) where
  /-- The Fourier coefficients (as an `ℓ²` element). -/
  coeff : Coeff n
  /-- The weighted norm is finite: `Σ_k (1+|k|²)|coeff k|² < ∞`. -/
  mem : Summable fun k : Fin n → ℤ => weight n k * ‖coeff k‖ ^ 2

namespace H1Torus

variable {n : ℕ}

/-- The underlying coefficient sequence. -/
@[coe, reducible]
def toCoeff (x : H1Torus n) : Coeff n := x.coeff

instance : Coe (H1Torus n) (Coeff n) := ⟨toCoeff⟩

@[simp]
lemma coeff_toCoeff (x : H1Torus n) : x.coeff = (x : Coeff n) := rfl

-- The `Summable`-closure of the weighted-norm predicate. These helpers are stated with
-- `x.coeff k` (not the coercion `(x : Coeff n) k`) so that the pointwise equalities reduce by
-- `rfl` in the instances below.
private lemma weighted_sq_le_two_mul (x y : H1Torus n) (k : Fin n → ℤ) :
    weight n k * ‖x.coeff k + y.coeff k‖ ^ 2 ≤
      2 * (weight n k * ‖x.coeff k‖ ^ 2) + 2 * (weight n k * ‖y.coeff k‖ ^ 2) := by
  have hnorm : ‖x.coeff k + y.coeff k‖ ^ 2 ≤ 2 * ‖x.coeff k‖ ^ 2 + 2 * ‖y.coeff k‖ ^ 2 := by
    have h := norm_add_le (a := x.coeff k) (b := y.coeff k)
    have h' : |‖x.coeff k + y.coeff k‖| ≤ |‖x.coeff k‖ + ‖y.coeff k‖| := by
      simpa [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using h
    have hsq := sq_le_sq.mpr h'
    nlinarith [sq_nonneg (‖x.coeff k‖ - ‖y.coeff k‖)]
  have hw : 0 ≤ weight n k := by
    unfold weight
    positivity
  calc
    weight n k * ‖x.coeff k + y.coeff k‖ ^ 2
        ≤ weight n k * (2 * ‖x.coeff k‖ ^ 2 + 2 * ‖y.coeff k‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left hnorm hw
    _ = 2 * (weight n k * ‖x.coeff k‖ ^ 2) + 2 * (weight n k * ‖y.coeff k‖ ^ 2) := by ring

private lemma summable_weighted_add (x y : H1Torus n) :
    Summable fun k : Fin n → ℤ => weight n k * ‖x.coeff k + y.coeff k‖ ^ 2 := by
  refine Summable.of_norm_bounded
    (g := fun k => 2 * (weight n k * ‖x.coeff k‖ ^ 2) + 2 * (weight n k * ‖y.coeff k‖ ^ 2)) ?_ ?_
  · simpa [mul_assoc] using ((x.mem.mul_left (2 : ℝ)).add (y.mem.mul_left (2 : ℝ)))
  · intro k
    have hw : 0 ≤ weight n k := by
      unfold weight
      positivity
    simpa [abs_of_nonneg hw] using (weighted_sq_le_two_mul x y k)

private lemma summable_weighted_smul (c : ℂ) (x : H1Torus n) :
    Summable fun k : Fin n → ℤ => weight n k * ‖c • x.coeff k‖ ^ 2 := by
  exact (x.mem.mul_left (‖c‖ ^ 2)).congr (fun k => by
    simp
    ring_nf)

private lemma zero_weighted_mem (n : ℕ) :
    Summable fun k : Fin n → ℤ => weight n k * ‖(0 : Coeff n) k‖ ^ 2 := by
  -- the weighted norm of the zero sequence is identically `0`
  simp

private lemma add_weighted_mem (x y : H1Torus n) :
    Summable fun k : Fin n → ℤ => weight n k * ‖(x.coeff + y.coeff) k‖ ^ 2 := by
  -- `(x.coeff + y.coeff) k = x.coeff k + y.coeff k` pointwise (rfl)
  simpa using (summable_weighted_add x y)

private lemma smul_weighted_mem (c : ℂ) (x : H1Torus n) :
    Summable fun k : Fin n → ℤ => weight n k * ‖(c • x.coeff) k‖ ^ 2 := by
  -- `(c • x.coeff) k = c • x.coeff k` pointwise (rfl)
  simpa using (summable_weighted_smul c x)

/-- Pointwise zero. -/
instance : Zero (H1Torus n) where
  zero := { coeff := 0, mem := zero_weighted_mem n }

/-- Pointwise addition. -/
instance : Add (H1Torus n) where
  add x y := { coeff := x.coeff + y.coeff, mem := add_weighted_mem x y }

/-- Pointwise scalar multiplication. -/
instance : SMul ℂ (H1Torus n) where
  smul c x := { coeff := c • x.coeff, mem := smul_weighted_mem c x }

private lemma neg_weighted_mem (x : H1Torus n) :
    Summable fun k : Fin n → ℤ => weight n k * ‖(-x.coeff) k‖ ^ 2 := by
  -- `(-x.coeff) k = -x.coeff k = (-1 : ℂ) • x.coeff k` pointwise
  simpa [neg_smul] using (smul_weighted_mem (-1 : ℂ) x)

/-- Pointwise negation. -/
instance : Neg (H1Torus n) where
  neg x := { coeff := -x.coeff, mem := neg_weighted_mem x }

instance instAddCommGroup : AddCommGroup (H1Torus n) where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  sub x y := x + -y
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    intro x y z
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change (x.coeff k + y.coeff k) + z.coeff k = x.coeff k + (y.coeff k + z.coeff k)
    ring
  zero_add := by
    intro x
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change (0 : ℂ) + x.coeff k = x.coeff k
    ring
  add_zero := by
    intro x
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change x.coeff k + (0 : ℂ) = x.coeff k
    ring
  neg_add_cancel := by
    intro x
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change -x.coeff k + x.coeff k = 0
    ring
  add_comm := by
    intro x y
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change x.coeff k + y.coeff k = y.coeff k + x.coeff k
    ring

instance instModule : Module ℂ (H1Torus n) where
  one_smul := by
    intro x
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change (1 : ℂ) • x.coeff k = x.coeff k
    ring
  mul_smul := by
    intro a b x
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change (a * b) • x.coeff k = a • (b • x.coeff k)
    ring
  smul_zero := by
    intro a
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change a • (0 : ℂ) = 0
    ring
  smul_add := by
    intro a x y
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change a • (x.coeff k + y.coeff k) = a • x.coeff k + a • y.coeff k
    ring
  add_smul := by
    intro a b x
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change (a + b) • x.coeff k = a • x.coeff k + b • x.coeff k
    ring
  zero_smul := by
    intro x
    apply H1Torus.ext
    apply Subtype.ext
    funext k
    change (0 : ℂ) • x.coeff k = 0
    ring

end H1Torus

/-! ### The weighted inner product and the Hilbert-space structure

The weighted inner product `⟪x, y⟫ = Σ_k (1+|k|²) ⟪x k, y k⟫` is the pullback of the `ℓ²`
inner product along the scaling map `scale : x ↦ (sqrt (1+|k|²) • x k)ₖ` (an isometry onto
`Coeff n`). The `InnerProductSpace.Core` fields therefore follow from the `ℓ²` inner product and
the linearity of `scale`.
-/

/-- The square root of the weight `sqrt (1+|k|²)`, for the scaling map. -/
def scaleWeight (n : ℕ) (k : Fin n → ℤ) : ℝ := Real.sqrt (weight n k)

private lemma weight_nonneg (n : ℕ) (k : Fin n → ℤ) : 0 ≤ weight n k := by
  unfold weight
  positivity

private lemma scaleWeight_nonneg (n : ℕ) (k : Fin n → ℤ) : 0 ≤ scaleWeight n k := by
  exact Real.sqrt_nonneg _

private lemma scaleWeight_ne_zero (n : ℕ) (k : Fin n → ℤ) : scaleWeight n k ≠ 0 := by
  have hpos : 0 < weight n k := by
    unfold weight
    positivity
  exact Real.sqrt_ne_zero'.2 hpos

/-- The scaling map `x ↦ (sqrt (1+|k|²) • x k)ₖ` into `ℓ²(ℤⁿ, ℂ)`. -/
noncomputable def scale (x : H1Torus n) : Coeff n :=
  ⟨fun k => scaleWeight n k • x.coeff k, by
    -- Memℓp: Σ ‖√(w k) • x k‖² = Σ w k ‖x k‖² < ∞ (x.mem)
    have hsum : Summable (fun i : Fin n → ℤ => ‖scaleWeight n i • x.coeff i‖ ^ 2) := by
      refine (x.mem.congr (fun i => ?_))
      symm
      calc
        ‖scaleWeight n i • x.coeff i‖ ^ 2 = (scaleWeight n i * ‖x.coeff i‖) ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scaleWeight_nonneg n i)]
        _ = weight n i * ‖x.coeff i‖ ^ 2 := by
          have h : scaleWeight n i ^ 2 = weight n i := by
            unfold scaleWeight
            exact Real.sq_sqrt (weight_nonneg n i)
          rw [← h]
          ring_nf
    change Memℓp (fun k : Fin n → ℤ => scaleWeight n k • x.coeff k) 2
    simpa [Memℓp, Algebra.smul_def] using hsum⟩

private lemma scale_add (x y : H1Torus n) : scale (x + y) = scale x + scale y := by
  apply Subtype.ext
  funext k
  change scaleWeight n k • (x.coeff k + y.coeff k) = scaleWeight n k • x.coeff k + scaleWeight n k • y.coeff k
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  ring

private lemma scale_smul (c : ℂ) (x : H1Torus n) : scale (c • x) = c • scale x := by
  apply Subtype.ext
  funext k
  change scaleWeight n k • (c • x.coeff k) = c • (scaleWeight n k • x.coeff k)
  simp [Algebra.smul_def]
  ring

private lemma scale_injective : Function.Injective (scale (n := n)) := by
  intro x y h
  apply H1Torus.ext
  apply Subtype.ext
  funext k
  have hk := congrFun (congrArg Subtype.val h) k
  -- sqrt(w k) • x k = sqrt(w k) • y k ⟹ x k = y k (scaleWeight ≠ 0)
  have hk' : scaleWeight n k • x.coeff k = scaleWeight n k • y.coeff k := by
    dsimp [scale] at hk ⊢
    exact hk
  -- `r • z = (r : ℂ) * z`, so injectivity of multiplication by the nonzero `(r : ℂ)` applies.
  rw [Algebra.smul_def, Algebra.smul_def] at hk'
  have hnz : (algebraMap ℝ ℂ) (scaleWeight n k) ≠ 0 := by
    exact (map_ne_zero (algebraMap ℝ ℂ)).2 (scaleWeight_ne_zero n k)
  exact (mul_left_cancel₀ hnz hk')

/-- The weighted inner product `⟪x, y⟫ = Σ_k (1+|k|²) ⟪x k, y k⟫`, as the pullback of the `ℓ²`
  inner product along `scale`. -/
noncomputable def innerH1 (x y : H1Torus n) : ℂ := ⟪scale x, scale y⟫_ℂ

instance : Inner ℂ (H1Torus n) where
  inner := innerH1

private lemma h1_conj_inner_symm (x y : H1Torus n) : conj (innerH1 y x) = innerH1 x y := by
  simp [innerH1]

private lemma h1_re_inner_nonneg (x : H1Torus n) : 0 ≤ re (innerH1 x x) := by
  simpa [innerH1] using (inner_self_nonneg (𝕜 := ℂ) (x := scale x))

private lemma h1_add_left (x y z : H1Torus n) : innerH1 (x + y) z = innerH1 x z + innerH1 y z := by
  calc
    innerH1 (x + y) z = ⟪scale (x + y), scale z⟫_ℂ := by rfl
    _ = ⟪scale x + scale y, scale z⟫_ℂ := by rw [scale_add]
    _ = ⟪scale x, scale z⟫_ℂ + ⟪scale y, scale z⟫_ℂ := by
          simpa using (InnerProductSpace.add_left (𝕜 := ℂ) (scale x) (scale y) (scale z))
    _ = innerH1 x z + innerH1 y z := by rfl

private lemma h1_smul_left (x y : H1Torus n) (c : ℂ) : innerH1 (c • x) y = conj c * innerH1 x y := by
  calc
    innerH1 (c • x) y = ⟪scale (c • x), scale y⟫_ℂ := by rfl
    _ = ⟪c • scale x, scale y⟫_ℂ := by rw [scale_smul]
    _ = conj c * ⟪scale x, scale y⟫_ℂ := by
          simpa using (InnerProductSpace.smul_left (𝕜 := ℂ) (scale x) (scale y) c)
    _ = conj c * innerH1 x y := by rfl

private lemma scale_zero : scale (0 : H1Torus n) = 0 := by
  apply Subtype.ext
  funext k
  change scaleWeight n k • (0 : ℂ) = ((0 : Coeff n) : (Fin n → ℤ) → ℂ) k
  rw [smul_zero]
  simp

private lemma h1_definite (x : H1Torus n) : innerH1 x x = 0 → x = 0 := by
  intro hx
  -- ⟪scale x, scale x⟫ = 0 ⟹ scale x = 0 ⟹ x = 0
  have hsc : scale x = 0 := by
    exact (inner_self_eq_zero (𝕜 := ℂ) (x := scale x)).1 (by simpa [innerH1] using hx)
  have hx' : scale x = scale (0 : H1Torus n) := by
    rw [hsc, scale_zero]
  exact scale_injective hx'

/-- The weighted inner product core (without the definiteness proof). -/
@[instance_reducible]
noncomputable def h1PreCore : PreInnerProductSpace.Core ℂ (H1Torus n) :=
  { inner := innerH1
    conj_inner_symm := h1_conj_inner_symm
    re_inner_nonneg := h1_re_inner_nonneg
    add_left := h1_add_left
    smul_left := h1_smul_left }

/-- The weighted inner product core with the positive-definiteness. -/
@[instance_reducible]
noncomputable def h1Core : InnerProductSpace.Core ℂ (H1Torus n) :=
  { inner := innerH1
    conj_inner_symm := h1_conj_inner_symm
    re_inner_nonneg := h1_re_inner_nonneg
    add_left := h1_add_left
    smul_left := h1_smul_left
    definite := h1_definite }

/-- The normed group structure on `H¹(Tⁿ)` (the weighted norm). -/
noncomputable instance instNormedAddCommGroupH1Torus : NormedAddCommGroup (H1Torus n) :=
  h1Core.toNormedAddCommGroup

/-- `H¹(Tⁿ)` with the weighted inner product `⟪x, y⟫ = Σ_k (1+|k|²) ⟪x k, y k⟫`. -/
noncomputable instance instInnerProductSpaceH1Torus : InnerProductSpace ℂ (H1Torus n) :=
  InnerProductSpace.ofCore h1PreCore

/-! ### The embedding `H¹(Tⁿ) ↪ L²(Tⁿ)` and Rellich–Kondrachov compactness

The embedding is the *identity on Fourier coefficients*: `h1TorusToL2 x := Σ_k (x.coeff k) e_k`
(`fourierRepr.symm (x : Coeff n)`). Note: the map `fourierRepr.symm ∘ scale` — the
`√(1-Δ)`-scaled synthesis — would be an *isometric equivalence* onto `L²(Tⁿ)` (hence **not**
compact, by `isCompactOperator_id_iff_finiteDimensional`), so the embedding must use the raw
coefficients `x.coeff`, not the `scale`-scaled ones. Continuity: `‖f‖₂² = Σ|f̂ k|² ≤ Σ (1+|k|²)|f̂ k|²
= ‖f‖₁²`.
-/

/-- `scale` preserves the norm: `‖scale x‖ = ‖x‖` (both norms are the weighted `ℓ²` norm). -/
private lemma scale_norm_map (x : H1Torus n) : ‖scale x‖ = ‖x‖ := by
  have hsq : ‖scale x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (scale x)]
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x]
    rfl
  have habs : |‖scale x‖| = |‖x‖| :=
    (sq_eq_sq_iff_abs_eq_abs (‖scale x‖) (‖x‖)).mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private def scaleₗ : H1Torus n →ₗ[ℂ] Coeff n where
  toFun := scale
  map_add' := scale_add
  map_smul' := scale_smul

/-- The scaling map as a continuous linear map `H¹(Tⁿ) →L[ℂ] ℓ²(ℤⁿ, ℂ)`. -/
noncomputable def scaleCLM : H1Torus n →L[ℂ] Coeff n :=
  scaleₗ.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact le_of_eq (scale_norm_map x))

/-! ### Completeness: `H¹(Tⁿ)` is a Hilbert space

`scale` is a *bijective isometry* onto `Coeff n = ℓ²(ℤⁿ, ℂ)` — the inverse
`scaleInv : y ↦ (√(1+|k|²))⁻¹ • y k` lands in `H¹(Tⁿ)` because the weighted sum of the
coefficients `(√(1+|k|²))⁻¹ • y k` is exactly `Σ_k ‖y k‖²`, finite since `y ∈ ℓ²`. Hence
`H¹(Tⁿ) ≃ₗᵢ[ℂ] ℓ²(ℤⁿ, ℂ)` and completeness transfers from `ℓ²` (`IsometryEquiv.completeSpace`,
`Mathlib.Topology.MetricSpace.Isometry`). Search-first: `UniformEquiv.completeSpace_iff`
(`Mathlib.Topology.UniformSpace.Equiv`) and `IsometryEquiv.completeSpace` both exist; the latter
needs no extra uniform structure.
-/

/-- The coefficients of the inverse of `scale`: `k ↦ (√(1+|k|²))⁻¹ • y k`, an `ℓ²` element
  (pointwise `‖·‖² ≤ ‖y k‖²`, summable with `y`). -/
private lemma scaleInv_memCoeff (y : Coeff n) :
    Memℓp (fun k : Fin n → ℤ => (scaleWeight n k)⁻¹ • (y : (Fin n → ℤ) → ℂ) k) 2 := by
  have hsum : Summable fun k : Fin n → ℤ => ‖(scaleWeight n k)⁻¹ • (y : (Fin n → ℤ) → ℂ) k‖ ^ 2 := by
    have hsumy : Summable fun k : Fin n → ℤ => ‖(y : (Fin n → ℤ) → ℂ) k‖ ^ 2 := by
      have hmem : Memℓp (fun k : Fin n → ℤ => (y : (Fin n → ℤ) → ℂ) k) 2 := lp.memℓp y
      simpa using (memℓp_gen_iff (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hmem
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsumy
    · exact sq_nonneg _
    · -- ‖(√w)⁻¹ • y k‖² ≤ ‖y k‖² since (√w)⁻¹ ≤ 1
      have hle : (scaleWeight n k)⁻¹ ≤ 1 := by
        have hw : 1 ≤ weight n k := by
          unfold weight
          nlinarith [sq_nonneg (‖k‖ : ℝ)]
        have hsw : 1 ≤ scaleWeight n k := by
          unfold scaleWeight
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hw
        exact inv_le_one_of_one_le₀ hsw
      have hnn : 0 ≤ (scaleWeight n k)⁻¹ := inv_nonneg.mpr (scaleWeight_nonneg n k)
      have hnn' : 0 ≤ (scaleWeight n k)⁻¹ * ‖(y : (Fin n → ℤ) → ℂ) k‖ :=
        mul_nonneg hnn (norm_nonneg _)
      have hle' : (scaleWeight n k)⁻¹ * ‖(y : (Fin n → ℤ) → ℂ) k‖ ≤ ‖(y : (Fin n → ℤ) → ℂ) k‖ := by
        calc
          (scaleWeight n k)⁻¹ * ‖(y : (Fin n → ℤ) → ℂ) k‖ ≤ 1 * ‖(y : (Fin n → ℤ) → ℂ) k‖ := by
                exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = ‖(y : (Fin n → ℤ) → ℂ) k‖ := by ring
      rw [norm_smul]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      simpa [pow_two] using (mul_self_le_mul_self hnn' hle')
  change Memℓp (fun k : Fin n → ℤ => (scaleWeight n k)⁻¹ • (y : (Fin n → ℤ) → ℂ) k) 2
  simpa [Memℓp] using hsum

/-- The weighted `H¹`-sum of the inverse-scaled coefficients is `Σ_k ‖y k‖²`. -/
private lemma scaleInv_mem (y : Coeff n) :
    Summable (fun k : Fin n → ℤ => weight n k * ‖(scaleWeight n k)⁻¹ • (y : (Fin n → ℤ) → ℂ) k‖ ^ 2) := by
  have hsum : Summable fun k : Fin n → ℤ => ‖(y : (Fin n → ℤ) → ℂ) k‖ ^ 2 := by
    have hmem : Memℓp (fun k : Fin n → ℤ => (y : (Fin n → ℤ) → ℂ) k) 2 := lp.memℓp y
    simpa using (memℓp_gen_iff (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hmem
  refine hsum.congr (fun k => ?_)
  -- ‖y k‖² = w k * ‖(√(w k))⁻¹ • y k‖²
  have hw0 : 0 < weight n k := by
    unfold weight
    nlinarith [sq_nonneg (‖k‖ : ℝ)]
  have hs : scaleWeight n k ^ 2 = weight n k := by
    unfold scaleWeight
    exact Real.sq_sqrt (le_of_lt hw0)
  have hident : weight n k * ((scaleWeight n k)⁻¹) ^ 2 = 1 := by
    calc
      weight n k * ((scaleWeight n k)⁻¹) ^ 2
          = weight n k * ((scaleWeight n k) ^ 2)⁻¹ := by rw [inv_pow]
      _ = weight n k * (weight n k)⁻¹ := by rw [hs]
      _ = 1 := by exact mul_inv_cancel₀ (ne_of_gt hw0)
  have hnn : 0 ≤ (scaleWeight n k)⁻¹ := inv_nonneg.mpr (scaleWeight_nonneg n k)
  calc
    ‖(y : (Fin n → ℤ) → ℂ) k‖ ^ 2
        = 1 * ‖(y : (Fin n → ℤ) → ℂ) k‖ ^ 2 := by ring
    _ = (weight n k * ((scaleWeight n k)⁻¹) ^ 2) * ‖(y : (Fin n → ℤ) → ℂ) k‖ ^ 2 := by rw [← hident]
    _ = weight n k * (((scaleWeight n k)⁻¹) ^ 2 * ‖(y : (Fin n → ℤ) → ℂ) k‖ ^ 2) := by rw [mul_assoc]
    _ = weight n k * ‖(scaleWeight n k)⁻¹ • (y : (Fin n → ℤ) → ℂ) k‖ ^ 2 := by
            rw [norm_smul]
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]
            ring

/-- The inverse of `scale`: `y ↦ (√(1+|k|²))⁻¹ • y k`. -/
noncomputable def scaleInv (y : Coeff n) : H1Torus n :=
  { coeff := ⟨fun k => (scaleWeight n k)⁻¹ • y k, scaleInv_memCoeff y⟩
    mem := scaleInv_mem y }

private lemma scale_right_inv (y : Coeff n) : scale (scaleInv y) = y := by
  apply Subtype.ext
  funext k
  change scaleWeight n k • ((scaleWeight n k)⁻¹ • (y : (Fin n → ℤ) → ℂ) k) = (y : (Fin n → ℤ) → ℂ) k
  rw [smul_smul]
  rw [mul_inv_cancel₀ (scaleWeight_ne_zero n k)]
  simp

private lemma scale_left_inv (x : H1Torus n) : scaleInv (scale x) = x := by
  apply H1Torus.ext
  apply Subtype.ext
  funext k
  change (scaleWeight n k)⁻¹ • (scaleWeight n k • (x : Coeff n) k) = (x : Coeff n) k
  rw [smul_smul]
  rw [inv_mul_cancel₀ (scaleWeight_ne_zero n k)]
  simp

/-- `scale` as a bijective linear isometry `H¹(Tⁿ) ≃ₗᵢ[ℂ] ℓ²(ℤⁿ, ℂ)`. -/
noncomputable def scaleEquiv : H1Torus n ≃ₗᵢ[ℂ] Coeff n :=
  { toLinearEquiv :=
      { toFun := scale
        invFun := scaleInv
        left_inv := scale_left_inv
        right_inv := scale_right_inv
        map_add' := scale_add
        map_smul' := scale_smul }
    norm_map' := scale_norm_map }

@[simp]
lemma scaleEquiv_apply (x : H1Torus n) (k : Fin n → ℤ) :
    scaleEquiv x k = scaleWeight n k • x.coeff k := rfl

@[simp]
lemma scaleEquiv_symm_coeff (c : Coeff n) (k : Fin n → ℤ) :
    (scaleEquiv.symm c).coeff k = (scaleWeight n k)⁻¹ • c k := rfl

/-- `H¹(Tⁿ)` is complete: it is isometric to the complete space `ℓ²(ℤⁿ, ℂ)`. -/
noncomputable instance instCompleteSpaceH1Torus : CompleteSpace (H1Torus n) :=
  (scaleEquiv).toIsometryEquiv.completeSpace

/-- The coefficient map `x ↦ x.coeff`, as a linear map. -/
private def toCoeffₗ : H1Torus n →ₗ[ℂ] Coeff n where
  toFun := fun x => (x : Coeff n)
  map_add' := by
    intro x y
    apply Subtype.ext
    rfl
  map_smul' := by
    intro c x
    apply Subtype.ext
    rfl

/-- The raw Fourier coefficients have `ℓ²`-norm bounded by the `H¹` norm: `‖x.coeff‖ ≤ ‖x‖`
  (pointwise `‖x.coeff k‖ ≤ ‖√(1+|k|²) • x.coeff k‖` since `√(1+|k|²) ≥ 1`, then `lp.norm_mono`). -/
private lemma coeff_norm_le_norm (x : H1Torus n) : ‖(x : Coeff n)‖ ≤ ‖x‖ := by
  have hpoint : ∀ k : Fin n → ℤ, ‖(x : Coeff n) k‖ ≤ ‖scale x k‖ := by
    intro k
    have hsw1 : 1 ≤ scaleWeight n k := by
      have hw : 1 ≤ weight n k := by
        unfold weight
        nlinarith [sq_nonneg (‖k‖ : ℝ)]
      unfold scaleWeight
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hw
    change ‖(x : Coeff n) k‖ ≤ ‖scaleWeight n k • (x : Coeff n) k‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scaleWeight_nonneg n k)]
    calc
      ‖(x : Coeff n) k‖ = 1 * ‖(x : Coeff n) k‖ := by ring
      _ ≤ scaleWeight n k * ‖(x : Coeff n) k‖ := by
            exact mul_le_mul_of_nonneg_right hsw1 (norm_nonneg _)
  calc
    ‖(x : Coeff n)‖ ≤ ‖scale x‖ := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) hpoint
    _ = ‖x‖ := scale_norm_map x

/-- The coefficient map `x ↦ x.coeff`, continuous (norm ≤ 1). -/
private def toCoeffCLM : H1Torus n →L[ℂ] Coeff n :=
  toCoeffₗ.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact coeff_norm_le_norm x)

/-- The linear map underlying the embedding `H¹(Tⁿ) → L²(Tⁿ)`: the Fourier synthesis
  `f ↦ Σₖ f̂ k eₖ` — the identity on Fourier coefficients. -/
private def h1TorusToL2ₗ : H1Torus n →ₗ[ℂ] L2T n where
  toFun := fun x => (fourierRepr n).symm (x : Coeff n)
  map_add' := by
    intro x y
    change (fourierRepr n).symm ((x : Coeff n) + (y : Coeff n))
        = (fourierRepr n).symm (x : Coeff n) + (fourierRepr n).symm (y : Coeff n)
    simp
  map_smul' := by
    intro c x
    change (fourierRepr n).symm (c • (x : Coeff n)) = c • (fourierRepr n).symm (x : Coeff n)
    simp

/-- The continuous embedding `H¹(Tⁿ) →L[ℂ] L²(Tⁿ)` — the Fourier synthesis
  `f ↦ Σₖ f̂ k eₖ` (identity on coefficients), with `‖f‖₂ ≤ ‖f‖₁`. -/
noncomputable def h1TorusToL2 : H1Torus n →L[ℂ] L2T n :=
  h1TorusToL2ₗ.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact (h1TorusToL2_norm_eq_aux x).le.trans (coeff_norm_le_norm x))
  where
    h1TorusToL2_norm_eq_aux (x : H1Torus n) : ‖(fourierRepr n).symm (x : Coeff n)‖ = ‖(x : Coeff n)‖ := by
      exact (fourierRepr n).symm.norm_map (x : Coeff n)

/-- The norm bound of the embedding: `‖f‖₂ ≤ ‖f‖₁`. -/
lemma h1TorusToL2_norm_le (f : H1Torus n) : ‖h1TorusToL2 (n := n) f‖ ≤ ‖f‖ := by
  change ‖(fourierRepr n).symm (f : Coeff n)‖ ≤ ‖f‖
  exact ((fourierRepr n).symm.norm_map (f : Coeff n)).le.trans (coeff_norm_le_norm f)

/-- Torus synthesis recovers the coefficients of the Sobolev element. -/
@[simp]
lemma fourierRepr_h1TorusToL2 (f : H1Torus n) :
    fourierRepr n (h1TorusToL2 f) = f.coeff := by
  change fourierRepr n ((fourierRepr n).symm f.coeff) = f.coeff
  exact (fourierRepr n).apply_symm_apply f.coeff

theorem h1TorusToL2_injective (n : ℕ) : Function.Injective (h1TorusToL2 (n := n)) := by
  intro f g h
  apply H1Torus.ext
  simpa only [fourierRepr_h1TorusToL2] using congrArg (fourierRepr n) h

-- The dense-range proof is adapted from PeriodicEigen/FiberOperator.lean.
private lemma basis_mem_range_h1TorusToL2 (n : ℕ) (i : Fin n → ℤ) :
    mFourierBasis (d := Fin n) i ∈ Set.range (h1TorusToL2 (n := n)) := by
  have hsum : Summable (fun k : Fin n → ℤ =>
      weight n k * ‖(lp.single 2 i (1 : ℂ) : Coeff n) k‖ ^ 2) := by
    refine (hasSum_sum_of_ne_finset_zero (s := {i}) ?_).summable
    intro k hk
    have hk' : k ≠ i := by simpa using hk
    simp [lp.single, hk']
  refine ⟨⟨lp.single 2 i (1 : ℂ), hsum⟩, ?_⟩
  change (fourierRepr n).symm (lp.single 2 i (1 : ℂ) : Coeff n) = mFourierBasis (d := Fin n) i
  exact (mFourierBasis (d := Fin n)).repr_symm_single i

/-- The image of the embedding contains the dense span of the Fourier basis. -/
theorem h1TorusToL2_denseRange (n : ℕ) : DenseRange (h1TorusToL2 (n := n)) := by
  have hspan₀ : Dense ((Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n)))) :
      Set (L2T n)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (mFourierBasis (d := Fin n)).dense_span
  apply hspan₀.mono
  have hspan : Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n))) ≤
      (h1TorusToL2 (n := n)).range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact basis_mem_range_h1TorusToL2 n i
  exact hspan

/-- The countable Fourier basis has a dense span in torus (L^2). -/
theorem separableSpace_L2T (n : ℕ) : TopologicalSpace.SeparableSpace (L2T n) := by
  have hspan : Dense ((Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n)))) :
      Set (L2T n)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (mFourierBasis (d := Fin n)).dense_span
  exact hspan.isSeparable_iff.mp (Set.countable_range _).isSeparable.span

/-! ### The finite-rank Fourier truncations and Rellich–Kondrachov on the torus

The truncation `P_N x := Σ_{‖k‖≤N} (x.coeff k) e_k` is finite-rank (its image lies in the span of
the finitely many basis vectors with `‖k‖ ≤ N` — a finite-dimensional space, so the operator is
compact via `isCompactOperator_of_locallyCompactSpace_rng` on the factorisation through the finite
mode set), and `‖f − P_N f‖₂ ≤ (1+N²)^{-1/2}‖f‖₁` (the tail modes have `1+|k|² ≥ 1+N²`), so
`P_N → h1TorusToL2` in operator norm and `isCompactOperator_of_tendsto`
(`Mathlib.Analysis.Normed.Operator.Compact.Basic`) yields the compact embedding.
-/

/-- The truncation bound `(1+N²)^{-1/2}`. -/
def truncBound (N : ℕ) : ℝ := (Real.sqrt (1 + (N : ℝ) ^ 2))⁻¹

private lemma truncBound_nonneg (N : ℕ) : 0 ≤ truncBound N := by
  unfold truncBound
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- The finite set of Fourier modes `{k : ℤⁿ | ‖k‖ ≤ N}` — bounded in the sup norm, hence a
  subset of the product of the integer intervals `[-N, N]`, hence finite. -/
private lemma modeSet_finite (n N : ℕ) :
    ({k : Fin n → ℤ | (‖k‖ : ℝ) ≤ (N : ℝ)} : Set (Fin n → ℤ)).Finite := by
  let t : Fin n → Set ℤ := fun _ => Set.Icc (-(N : ℤ)) (N : ℤ)
  have hfin : (Set.univ.pi t).Finite := by
    refine Set.Finite.pi ?_
    intro i
    exact Set.finite_Icc (-(N : ℤ)) (N : ℤ)
  refine hfin.subset ?_
  intro k hk i _
  have h1 : ‖k i‖ ≤ ‖k‖ := norm_le_pi_norm k i
  have h2 : ‖k i‖ ≤ (N : ℝ) := h1.trans hk
  rw [Int.norm_eq_abs] at h2
  dsimp [t]
  rw [Set.mem_Icc]
  exact_mod_cast (abs_le.mp h2)

/-- The `Finset` of modes with `‖k‖ ≤ N`. -/
private def modeFinset (n N : ℕ) : Finset (Fin n → ℤ) := (modeSet_finite n N).toFinset

/-- The Fourier coefficient truncation `c ↦ (if ‖k‖ ≤ N then c k else 0)ₖ` on `ℓ²(ℤⁿ, ℂ)`. -/
private def truncCoeff (n N : ℕ) (c : Coeff n) : Coeff n :=
  ⟨fun k => if k ∈ modeFinset n N then (c : (Fin n → ℤ) → ℂ) k else 0, by
    -- `Memℓp`: pointwise `‖·‖² ≤ ‖c k‖²`, summable with `c`
    have hsumy : Summable fun k : Fin n → ℤ => ‖(c : (Fin n → ℤ) → ℂ) k‖ ^ 2 := by
      have hmem : Memℓp (fun k : Fin n → ℤ => (c : (Fin n → ℤ) → ℂ) k) 2 := lp.memℓp c
      simpa using (memℓp_gen_iff (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hmem
    have hle : ∀ k : Fin n → ℤ, ‖(if k ∈ modeFinset n N then (c : (Fin n → ℤ) → ℂ) k else 0)‖ ^ 2 ≤ ‖(c : (Fin n → ℤ) → ℂ) k‖ ^ 2 := by
      intro k
      by_cases hk : k ∈ modeFinset n N
      · simp [hk]
      · simp [hk]
    have hnonneg : ∀ k : Fin n → ℤ, 0 ≤ ‖(if k ∈ modeFinset n N then (c : (Fin n → ℤ) → ℂ) k else 0)‖ ^ 2 := by
      intro k
      exact sq_nonneg _
    have hsum : Summable (fun k : Fin n → ℤ => ‖(if k ∈ modeFinset n N then (c : (Fin n → ℤ) → ℂ) k else 0)‖ ^ 2) :=
      Summable.of_nonneg_of_le hnonneg hle hsumy
    change Memℓp (fun k : Fin n → ℤ => if k ∈ modeFinset n N then (c : (Fin n → ℤ) → ℂ) k else 0) 2
    simpa [Memℓp] using hsum⟩

/-- Pointwise evaluation of the truncation: `(truncCoeff N c) k` keeps `c k` iff `‖k‖ ≤ N`. -/
private lemma truncCoeff_apply (n N : ℕ) (c : Coeff n) (k : Fin n → ℤ) :
    (truncCoeff n N c) k = if k ∈ modeFinset n N then (c : (Fin n → ℤ) → ℂ) k else 0 := by
  rfl

/-- `truncCoeff N` as a linear map (pointwise). -/
private def truncCoeffₗ (n N : ℕ) : Coeff n →ₗ[ℂ] Coeff n where
  toFun := truncCoeff n N
  map_add' := by
    intro c d
    apply Subtype.ext
    funext k
    rw [truncCoeff_apply]
    change (if k ∈ modeFinset n N then (c : (Fin n → ℤ) → ℂ) k + (d : (Fin n → ℤ) → ℂ) k else 0)
        = (if k ∈ modeFinset n N then (c : (Fin n → ℤ) → ℂ) k else 0) + (if k ∈ modeFinset n N then (d : (Fin n → ℤ) → ℂ) k else 0)
    by_cases hk : k ∈ modeFinset n N
    · rw [if_pos hk, if_pos hk, if_pos hk]
    · rw [if_neg hk, if_neg hk, if_neg hk]
      simp
  map_smul' := by
    intro a c
    apply Subtype.ext
    funext k
    rw [truncCoeff_apply]
    change (if k ∈ modeFinset n N then a • (c : (Fin n → ℤ) → ℂ) k else 0)
        = a • (if k ∈ modeFinset n N then (c : (Fin n → ℤ) → ℂ) k else 0)
    by_cases hk : k ∈ modeFinset n N
    · rw [if_pos hk, if_pos hk]
    · rw [if_neg hk, if_neg hk]
      simp

/-- The truncation is norm-nonincreasing: pointwise `‖·‖ ≤ ‖c k‖`, then `lp.norm_mono`. -/
private lemma truncCoeff_norm_le (n N : ℕ) (c : Coeff n) : ‖truncCoeff n N c‖ ≤ ‖c‖ := by
  have hpoint : ∀ k : Fin n → ℤ, ‖(truncCoeff n N c) k‖ ≤ ‖(c : (Fin n → ℤ) → ℂ) k‖ := by
    intro k
    rw [truncCoeff_apply]
    by_cases hk : k ∈ modeFinset n N
    · simp [hk]
    · simp [hk]
  exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) hpoint

/-- The Fourier truncation as a continuous linear map (norm ≤ 1). -/
private def truncCoeffCLM (n N : ℕ) : Coeff n →L[ℂ] Coeff n :=
  (truncCoeffₗ n N).mkContinuous 1 (fun c => by
    rw [one_mul]
    exact truncCoeff_norm_le n N c)

/-- Membership in the mode `Finset`: `k ∈ modeFinset n N` iff `‖k‖ ≤ N`. -/
private lemma mem_modeFinset (n N : ℕ) (k : Fin n → ℤ) :
    k ∈ modeFinset n N ↔ (‖k‖ : ℝ) ≤ (N : ℝ) := by
  unfold modeFinset
  exact Set.Finite.mem_toFinset (modeSet_finite n N)

/-- The restriction of the coefficients to the modes `‖k‖ ≤ N`, as a linear map into the
  functions on the (finite) mode set. -/
private def restrModeₗ (n N : ℕ) : Coeff n →ₗ[ℂ] ({k : Fin n → ℤ // k ∈ modeFinset n N} → ℂ) where
  toFun := fun c k => (c : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ)
  map_add' := by
    intro c d
    funext k
    rfl
  map_smul' := by
    intro a c
    funext k
    rfl

/-- The restriction map, continuous with norm ≤ 1 (each component is bounded by the norm). -/
private def restrModeCLM (n N : ℕ) : Coeff n →L[ℂ] ({k : Fin n → ℤ // k ∈ modeFinset n N} → ℂ) :=
  (restrModeₗ n N).mkContinuous 1 (fun c => by
    rw [one_mul]
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) c (k : Fin n → ℤ))

/-- The extension of the functions on the mode set to full coefficient sequences:
  `a ↦ (if k ∈ modeFinset N then a k else 0)ₖ`. -/
private def extModeₗ (n N : ℕ) : ({k : Fin n → ℤ // k ∈ modeFinset n N} → ℂ) →ₗ[ℂ] Coeff n where
  toFun := fun a => ⟨fun k => if h : k ∈ modeFinset n N then a ⟨k, h⟩ else 0, by
    -- `Memℓp`: the sequence has finite support (⊆ `modeFinset n N`)
    have hsum : Summable (fun k : Fin n → ℤ => ‖(if h : k ∈ modeFinset n N then a ⟨k, h⟩ else 0)‖ ^ 2) := by
      refine (hasSum_sum_of_ne_finset_zero (s := modeFinset n N) ?_).summable
      intro k hk
      simp [hk]
    change Memℓp (fun k : Fin n → ℤ => if h : k ∈ modeFinset n N then a ⟨k, h⟩ else 0) 2
    simpa [Memℓp] using hsum⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext k
    change (if h : k ∈ modeFinset n N then (a ⟨k, h⟩ + b ⟨k, h⟩) else 0)
        = (if h : k ∈ modeFinset n N then a ⟨k, h⟩ else 0) + (if h : k ∈ modeFinset n N then b ⟨k, h⟩ else 0)
    by_cases hk : k ∈ modeFinset n N
    · simp [hk]
    · simp [hk]
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext k
    change (if h : k ∈ modeFinset n N then c • a ⟨k, h⟩ else 0)
        = c • (if h : k ∈ modeFinset n N then a ⟨k, h⟩ else 0)
    by_cases hk : k ∈ modeFinset n N
    · simp [hk]
    · simp [hk]

/-- The extension map, continuous (the domain is finite-dimensional). -/
private def extModeCLM (n N : ℕ) : ({k : Fin n → ℤ // k ∈ modeFinset n N} → ℂ) →L[ℂ] Coeff n :=
  { toLinearMap := extModeₗ n N
    cont := (extModeₗ n N).continuous_of_finiteDimensional }

/-- The extension map is compact: its domain is locally compact (a finite-dimensional space). -/
private lemma isCompactOperator_extMode (n N : ℕ) : IsCompactOperator (extModeCLM n N) := by
  exact isCompactOperator_of_locallyCompactSpace_rng (extModeCLM n N)

/-- The truncation factors as the extension after the restriction (pointwise). -/
private lemma truncCoeff_eq_extMode_comp_restr (n N : ℕ) (c : Coeff n) :
    truncCoeff n N c = extModeₗ n N (restrModeₗ n N c) := by
  apply Subtype.ext
  funext k
  by_cases hk : k ∈ modeFinset n N
  · simp [truncCoeff, restrModeₗ, extModeₗ, hk]
  · simp [truncCoeff, restrModeₗ, extModeₗ, hk]

/-- The Fourier truncation is a compact operator (finite rank). -/
private lemma isCompactOperator_truncCoeffCLM (n N : ℕ) : IsCompactOperator (truncCoeffCLM n N) := by
  have hcomp : IsCompactOperator ((extModeCLM n N : ({k : Fin n → ℤ // k ∈ modeFinset n N} → ℂ) → Coeff n) ∘ restrModeCLM n N) :=
    IsCompactOperator.comp_clm (isCompactOperator_extMode n N) (restrModeCLM n N)
  have hfun : truncCoeffCLM n N = (extModeCLM n N).comp (restrModeCLM n N) := by
    apply ContinuousLinearMap.ext
    intro c
    change truncCoeff n N c = extModeₗ n N (restrModeₗ n N c)
    exact truncCoeff_eq_extMode_comp_restr n N c
  rw [hfun]
  exact hcomp

/-- The tail estimate: for a mode `k` with `‖k‖ > N`, `1 ≤ (1+N²)^{-1/2} · √(1+|k|²)`. -/
private lemma truncBound_mul_sqrt_weight_ge (n N : ℕ) (k : Fin n → ℤ) (hk : (N : ℝ) < ‖k‖) :
    1 ≤ truncBound N * Real.sqrt (weight n k) := by
  have hw : (1 + (N : ℝ) ^ 2) ≤ weight n k := by
    unfold weight
    have h2 : (N : ℝ) ^ 2 < (‖k‖ : ℝ) ^ 2 := by
      rw [sq_lt_sq]
      rw [abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)), abs_of_nonneg (norm_nonneg k)]
      exact hk
    nlinarith
  have hwpos : 0 < weight n k := by
    have h1 : 0 < 1 + (N : ℝ) ^ 2 := by positivity
    exact h1.trans_le hw
  have hsqrt : Real.sqrt (1 + (N : ℝ) ^ 2) ≤ Real.sqrt (weight n k) := Real.sqrt_le_sqrt hw
  have hpos : 0 < Real.sqrt (1 + (N : ℝ) ^ 2) := by
    exact Real.sqrt_pos.2 (by positivity : 0 < 1 + (N : ℝ) ^ 2)
  have hmul : (Real.sqrt (1 + (N : ℝ) ^ 2))⁻¹ * Real.sqrt (1 + (N : ℝ) ^ 2)
      ≤ (Real.sqrt (1 + (N : ℝ) ^ 2))⁻¹ * Real.sqrt (weight n k) := by
    exact mul_le_mul_of_nonneg_left hsqrt (le_of_lt (inv_pos.mpr hpos))
  simpa [truncBound, inv_mul_cancel₀ (ne_of_gt hpos)] using hmul

/-- The finite-rank truncation `P_N` of the embedding: `P_N x := Σ_{‖k‖≤N} (x.coeff k) e_k`. -/
private def h1TorusToL2Truncₗ (n N : ℕ) : H1Torus n →ₗ[ℂ] L2T n where
  toFun := fun x => (fourierRepr n).symm (truncCoeff n N (x : Coeff n))
  map_add' := by
    intro x y
    change (fourierRepr n).symm ((truncCoeffₗ n N) ((x : Coeff n) + (y : Coeff n)))
        = (fourierRepr n).symm ((truncCoeffₗ n N) (x : Coeff n)) + (fourierRepr n).symm ((truncCoeffₗ n N) (y : Coeff n))
    simp
  map_smul' := by
    intro c x
    change (fourierRepr n).symm ((truncCoeffₗ n N) (c • (x : Coeff n)))
        = c • (fourierRepr n).symm ((truncCoeffₗ n N) (x : Coeff n))
    simp

/-- The finite-rank truncation `P_N` of the embedding, continuous (norm ≤ 1). -/
noncomputable def h1TorusToL2Trunc (n N : ℕ) : H1Torus n →L[ℂ] L2T n :=
  (h1TorusToL2Truncₗ n N).mkContinuous 1 (fun x => by
    rw [one_mul]
    exact ((fourierRepr n).symm.norm_map (truncCoeff n N (x : Coeff n))).le.trans
      ((truncCoeff_norm_le n N (x : Coeff n)).trans (coeff_norm_le_norm x)))

/-- The truncation estimate: `‖f − P_N f‖₂ ≤ (1+N²)^{-1/2} ‖f‖₁`. -/
lemma h1TorusToL2_sub_trunc_le (n N : ℕ) (x : H1Torus n) :
    ‖h1TorusToL2 (n := n) x - h1TorusToL2Trunc n N x‖ ≤ truncBound N * ‖x‖ := by
  -- `fourierRepr` is an isometry, so the `L²`-distance is the `ℓ²`-distance of the coefficients.
  have hdiff : (fourierRepr n) (h1TorusToL2 (n := n) x - h1TorusToL2Trunc n N x)
      = (x : Coeff n) - truncCoeff n N (x : Coeff n) := by
    rw [map_sub]
    simp [h1TorusToL2, h1TorusToL2Trunc, h1TorusToL2ₗ, h1TorusToL2Truncₗ]
  have hrepr : ‖h1TorusToL2 (n := n) x - h1TorusToL2Trunc n N x‖
      = ‖(x : Coeff n) - truncCoeff n N (x : Coeff n)‖ := by
    rw [← (fourierRepr n).norm_map (h1TorusToL2 (n := n) x - h1TorusToL2Trunc n N x)]
    rw [hdiff]
  -- pointwise bound on the tail: `‖(x.coeff - trunc x.coeff) k‖ ≤ (1+N²)^{-1/2} ‖scale x k‖`
  have hpoint : ∀ k : Fin n → ℤ, ‖((x : Coeff n) - truncCoeff n N (x : Coeff n)) k‖ ≤ truncBound N * ‖scale x k‖ := by
    intro k
    by_cases hk : (‖k‖ : ℝ) ≤ (N : ℝ)
    · -- `k` is kept: the difference is `0`
      have hk' : k ∈ modeFinset n N := (mem_modeFinset n N k).2 hk
      have hkeval : (truncCoeff n N (x : Coeff n)) k = (x : Coeff n) k := by
        rw [truncCoeff_apply, if_pos hk']
      simp [hkeval]
      exact mul_nonneg (truncBound_nonneg N) (norm_nonneg _)
    · -- `k` is truncated away: `‖k‖ > N`
      have hk' : k ∉ modeFinset n N := (mem_modeFinset n N k).not.mpr hk
      have hkeval : (truncCoeff n N (x : Coeff n)) k = 0 := by
        rw [truncCoeff_apply, if_neg hk']
      have hklt : (N : ℝ) < ‖k‖ := lt_of_not_ge hk
      have hmain : 1 ≤ truncBound N * Real.sqrt (weight n k) := truncBound_mul_sqrt_weight_ge n N k hklt
      have hnorm : ‖scale x k‖ = Real.sqrt (weight n k) * ‖(x : Coeff n) k‖ := by
        change ‖scaleWeight n k • (x : Coeff n) k‖ = Real.sqrt (weight n k) * ‖(x : Coeff n) k‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scaleWeight_nonneg n k)]
        unfold scaleWeight
        rfl
      calc
        ‖((x : Coeff n) - truncCoeff n N (x : Coeff n)) k‖ = ‖(x : Coeff n) k‖ := by simp [hkeval]
        _ ≤ truncBound N * (Real.sqrt (weight n k) * ‖(x : Coeff n) k‖) := by
              calc
                ‖(x : Coeff n) k‖ = 1 * ‖(x : Coeff n) k‖ := by ring
                _ ≤ (truncBound N * Real.sqrt (weight n k)) * ‖(x : Coeff n) k‖ := by
                      exact mul_le_mul_of_nonneg_right hmain (norm_nonneg _)
                _ = truncBound N * (Real.sqrt (weight n k) * ‖(x : Coeff n) k‖) := by ring
        _ = truncBound N * ‖scale x k‖ := by rw [hnorm]
  -- apply the pointwise bound with `lp.norm_mono` on the scaled comparison sequence
  have hz : ∀ k : Fin n → ℤ, ‖((x : Coeff n) - truncCoeff n N (x : Coeff n)) k‖ ≤ ‖(truncBound N • scale x) k‖ := by
    intro k
    change ‖((x : Coeff n) - truncCoeff n N (x : Coeff n)) k‖ ≤ ‖truncBound N • (scale x k)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (truncBound_nonneg N)]
    exact hpoint k
  have hle : ‖(x : Coeff n) - truncCoeff n N (x : Coeff n)‖ ≤ truncBound N * ‖x‖ := by
    calc
      ‖(x : Coeff n) - truncCoeff n N (x : Coeff n)‖ ≤ ‖truncBound N • scale x‖ :=
            lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) hz
      _ = truncBound N * ‖scale x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (truncBound_nonneg N)]
      _ = truncBound N * ‖x‖ := by rw [scale_norm_map]
  rwa [hrepr]

/-- `fourierRepr.symm` as a continuous linear map (an isometry, norm ≤ 1). -/
private noncomputable def fourierSynth (n : ℕ) : Coeff n →L[ℂ] L2T n :=
  ((fourierRepr n).symm : Coeff n →ₗ[ℂ] L2T n).mkContinuous 1 (fun c => by
    rw [one_mul]
    exact ((fourierRepr n).symm.norm_map c).le)

/-- The operator-norm estimate: `‖P_N − h1TorusToL2‖ ≤ (1+N²)^{-1/2}`. -/
private lemma h1TorusToL2Trunc_sub_norm_le (n N : ℕ) :
    ‖h1TorusToL2Trunc n N - h1TorusToL2 (n := n)‖ ≤ truncBound N := by
  refine (ContinuousLinearMap.opNorm_le_iff (truncBound_nonneg N)).2 ?_
  intro x
  change ‖h1TorusToL2Trunc n N x - h1TorusToL2 (n := n) x‖ ≤ truncBound N * ‖x‖
  rw [norm_sub_rev]
  exact h1TorusToL2_sub_trunc_le n N x

/-- The truncation bound tends to `0`: `(1+N²)^{-1/2} → 0`. -/
private lemma tendsto_truncBound : Tendsto (fun N : ℕ => truncBound N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (1 + (N : ℝ) ^ 2 : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have h2 : Tendsto (fun N : ℕ => Real.sqrt (1 + (N : ℝ) ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  have h3 : Tendsto (fun N : ℕ => (Real.sqrt (1 + (N : ℝ) ^ 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h2
  simpa [truncBound] using h3

/-- The truncations converge to the embedding in operator norm: `P_N → h1TorusToL2`. -/
private lemma tendsto_h1TorusToL2Trunc (n : ℕ) :
    Tendsto (fun N : ℕ => h1TorusToL2Trunc n N) atTop (𝓝 (h1TorusToL2 (n := n))) := by
  exact (tendsto_iff_norm_sub_tendsto_zero (f := fun N : ℕ => h1TorusToL2Trunc n N)
    (a := atTop) (b := h1TorusToL2 (n := n))).2 (by
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ))) tendsto_truncBound
        (fun N => norm_nonneg (h1TorusToL2Trunc n N - h1TorusToL2 (n := n)))
        (fun N => h1TorusToL2Trunc_sub_norm_le n N))

/-- Each finite-rank truncation is a compact operator. -/
private lemma isCompactOperator_h1TorusToL2Trunc (n N : ℕ) :
    IsCompactOperator (h1TorusToL2Trunc n N) := by
  -- `P_N = fourierSynth ∘ truncCoeffCLM N ∘ toCoeffCLM`, and `truncCoeffCLM N` is compact
  have h1 : IsCompactOperator (truncCoeffCLM n N) := isCompactOperator_truncCoeffCLM n N
  have h2 : IsCompactOperator (truncCoeffCLM n N ∘ (toCoeffCLM (n := n))) :=
    IsCompactOperator.comp_clm h1 (toCoeffCLM (n := n))
  have h3 : IsCompactOperator ((fourierSynth n) ∘ (truncCoeffCLM n N ∘ (toCoeffCLM (n := n)))) :=
    IsCompactOperator.clm_comp h2 (fourierSynth n)
  have hfun : h1TorusToL2Trunc n N = (fourierSynth n).comp ((truncCoeffCLM n N).comp (toCoeffCLM (n := n))) := by
    apply ContinuousLinearMap.ext
    intro x
    change (fourierRepr n).symm (truncCoeff n N (x : Coeff n))
        = (fourierRepr n).symm (truncCoeff n N (x : Coeff n))
    rfl
  rw [hfun]
  exact h3

/-- The Fourier embedding of torus H¹ into torus L² is compact. -/
theorem isCompactOperator_h1TorusToL2 : IsCompactOperator (h1TorusToL2 (n := n)) := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun N => h1TorusToL2Trunc n N)
    (f := h1TorusToL2 (n := n)) (tendsto_h1TorusToL2Trunc (n := n)) ?_
  exact Filter.Eventually.of_forall (fun N => isCompactOperator_h1TorusToL2Trunc n N)

end FourierTorus

end FlatBands
