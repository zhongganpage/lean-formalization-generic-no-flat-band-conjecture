import PeriodicAcoustic.Class214NonlinearLimit
import PeriodicAcoustic.AffineRellichInputs

/-! The literal inverse-trace tensor path in the fixed weak Bloch graph. -/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class214

set_option backward.isDefEq.respectTransparency false

local instance graphNormedSpace (k : Phase) : NormedSpace ℂ (formGraph k) :=
  (Submodule.innerProductSpace (formGraph k)).toNormedSpace

/-- Constant-mode axial increment and compensating transverse subtraction. -/
def inverseTraceField (A : Field) (a b : ℝ) (t y : Fin 3) (s : ℝ) : Field :=
  affineField (affineField A (axialStiffnessField t) s) (axialStiffnessField y)
    (-inverseTraceSubtraction a b s)

/-- Positive elliptic background from the limiting transverse subtraction. -/
def inverseTraceFloorField (A : Field) (a b : ℝ) (y : Fin 3) : Field :=
  affineField A (axialStiffnessField y) (-(b^2/(a+b)))

private theorem floorBounded (A : Field) (hA : BoundedField A) (a b : ℝ) (y : Fin 3) :
    BoundedField (inverseTraceFloorField A a b y) :=
  affineField_bounded A (axialStiffnessField y) hA (axialStiffnessField_bounded y) (-(b^2/(a+b)))

/-- Nonnegative amount restored to the transverse coefficient at a finite
original scale. -/
def inverseTraceRestoration (a b r : ℝ) : ℝ :=
  b^2/(a+b)-inverseTraceSubtraction a b r⁻¹

theorem inverseTraceRestoration_bounds {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    0 ≤ inverseTraceRestoration a b r ∧ inverseTraceRestoration a b r ≤ b^2/(a+b) := by
  obtain ⟨hl,hu⟩ := inverseTraceSubtraction_bounds ha hb (inv_nonneg.mpr hr.le)
  unfold inverseTraceRestoration
  exact ⟨sub_nonneg.mpr hu.le,sub_le_self _ hl⟩

theorem inverseTraceRestoration_hasDerivAt {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    HasDerivAt (inverseTraceRestoration a b) (b^2*a^2/(a+b+a^2*r)^2) r := by
  change HasDerivAt (fun x : ℝ => b^2/(a+b)-inverseTraceSubtraction a b x⁻¹) _ r
  simp only [sub_eq_add_neg]
  exact (inverseTraceReciprocalSubtraction_hasDerivAt ha hb hr).const_add (b^2/(a+b))

private def directionEnergy (k : Phase) (y : Fin 3) : formGraph k →L[ℂ] formGraph k :=
  (formGraphGrad k y).adjoint.comp (formGraphGrad k y)

private theorem directionEnergy_pairing (k : Phase) (y : Fin 3) (u v : formGraph k) :
    inner ℂ v (directionEnergy k y u) = inner ℂ (formGraphGrad k y v) (formGraphGrad k y u) := by
  simp only [directionEnergy,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

private theorem directionEnergy_nonneg (k : Phase) (y : Fin 3) (u : formGraph k) :
    0 ≤ (inner ℂ u (directionEnergy k y u)).re := by
  rw [directionEnergy_pairing]
  exact inner_self_nonneg (𝕜 := ℂ)

private def inverseTraceGraphBackground (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (a b : ℝ) (y : Fin 3) (k : Phase) (r : ℝ) :
    formGraph k →L[ℂ] formGraph k :=
  axialBackgroundOperator (inverseTraceFloorField A a b y) (floorBounded A hA a b y) W k +
  (inverseTraceRestoration a b r : ℂ) • directionEnergy k y

private theorem inverseTraceGraphBackground_pairing (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (a b : ℝ) (t y : Fin 3) (k : Phase) (r : ℝ)
    (V U : formGraph k) :
    weakForm (inverseTraceField A a b t y r⁻¹) (formGraphEquiv k V) (formGraphEquiv k U) +
      inner ℂ (formGraphValue k V) (W (formGraphValue k U)) =
      (↑(r⁻¹) : ℂ) * inner ℂ (formGraphGrad k t V) (formGraphGrad k t U) +
      inner ℂ V (inverseTraceGraphBackground A hA W a b y k r U) := by
  let v := formGraphEquiv k V
  let u := formGraphEquiv k U
  change weakForm (inverseTraceField A a b t y r⁻¹) v u + inner ℂ v.val (W u.val) = _
  unfold inverseTraceField inverseTraceGraphBackground
  rw [affineField_weakForm _ _ (affineField_bounded A _ hA (axialStiffnessField_bounded t) _)
    (axialStiffnessField_bounded y),affineField_weakForm _ _ hA (axialStiffnessField_bounded t),
    weakForm_axialStiffnessField,weakForm_axialStiffnessField]
  simp only [add_apply,smul_apply,inner_add_right,
    inner_smul_right,inner_axialBackgroundOperator,directionEnergy_pairing]
  rw [show weakForm (inverseTraceFloorField A a b y) v u =
      weakForm A v u + ((-(b^2/(a+b)) : ℝ) : ℂ) * inner ℂ (v.grad y) (u.grad y) by
    unfold inverseTraceFloorField
    rw [affineField_weakForm _ _ hA (axialStiffnessField_bounded y),weakForm_axialStiffnessField]]
  change weakForm A v u + (↑(r⁻¹) : ℂ) * inner ℂ (v.grad t) (u.grad t) +
    (↑(-inverseTraceSubtraction a b r⁻¹) : ℂ) * inner ℂ (v.grad y) (u.grad y) +
    inner ℂ v.val (W u.val) =
      (↑(r⁻¹) : ℂ) * inner ℂ (v.grad t) (u.grad t) +
      (weakForm A v u + (↑(-(b^2/(a+b))) : ℂ) * inner ℂ (v.grad y) (u.grad y) +
        inner ℂ v.val (W u.val) +
          (↑(inverseTraceRestoration a b r) : ℂ) * inner ℂ (v.grad y) (u.grad y))
  unfold inverseTraceRestoration
  push_cast
  ring

/-- Physical limit of the actual inverse-trace path for a normalized
differentiated weak eigenbranch. The derivative term is exact for the
restored coordinate coefficient. -/
theorem inverseTrace_physical_branch_limit
    (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
    {a b ell w : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < ell) (hw : 0 < w)
    (t y : Fin 3) (k : Phase)
    (hFloor : RealElliptic (inverseTraceFloorField A a b y) ell) (hW : ComplexCoercive W w)
    (energy : ℝ → ℝ) (u : ℝ → formGraph k)
    (hu : ∀ r ∈ Ioo (0 : ℝ) 1, ‖formGraphValue k (u r)‖ = 1)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ v : formGraph k,
      weakForm (inverseTraceField A a b t y r⁻¹) (formGraphEquiv k v) (formGraphEquiv k (u r)) +
        inner ℂ (formGraphValue k v) (W (formGraphValue k (u r))) =
          (↑(energy r/r) : ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k (u r)))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt energy
      ((weakForm (inverseTraceFloorField A a b y) (formGraphEquiv k (u r)) (formGraphEquiv k (u r)) +
          inner ℂ (formGraphValue k (u r)) (W (formGraphValue k (u r)))).re +
        (inverseTraceRestoration a b r + r*(b^2*a^2/(a+b+a^2*r)^2)) *
          (inner ℂ (formGraphGrad k y (u r)) (formGraphGrad k y (u r))).re) r) :
    ∃ L ∈ axialSquareValues (k t), Tendsto energy (𝓝[>] 0) (𝓝 L) := by
  let H := inverseTraceGraphBackground A hA W a b y k
  let H₀ := axialBackgroundOperator (inverseTraceFloorField A a b y) (floorBounded A hA a b y) W k
  let D := directionEnergy k y
  let μ := fun r => b^2*a^2/(a+b+a^2*r)^2
  let speed := fun r => (inner ℂ (u r) (H r (u r))).re + r*μ r*(inner ℂ (u r) (D (u r))).re
  let M := ‖H₀‖+b^2/(a+b)*‖D‖+1
  have hH₀ := axialBackgroundOperator_coercive _ (floorBounded A hA a b y) W hFloor hW k
  have hM : 0 < M := by dsimp [M]; positivity
  have hPair (r : ℝ) (v w₁ : formGraph k) :
      inner ℂ v (H r w₁) = inner ℂ v (H₀ w₁) +
        (inverseTraceRestoration a b r : ℂ) * inner ℂ v (D w₁) := by
    unfold H H₀ D inverseTraceGraphBackground
    rw [add_apply,inner_add_right,smul_apply,inner_smul_right]
  refine inverseTrace_rescaled_branch_limit k t H energy speed u (lt_min he hw) hM
    ?_ ?_ ?_ hu ?_ ?_
  · intro r hr v
    have hh := hH₀ v
    rw [hPair,Complex.add_re,Complex.re_ofReal_mul]
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg
      (inverseTraceRestoration_bounds ha hb hr.1).1 (directionEnergy_nonneg k y v)))
  · intro r hr
    have hh := inverseTraceRestoration_bounds ha hb hr.1
    change ‖H₀ + (inverseTraceRestoration a b r : ℂ) • D‖ ≤ M
    refine (norm_add_le H₀ ((inverseTraceRestoration a b r : ℂ) • D)).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh.1]
    calc
      _ ≤ ‖H₀‖ + (b^2/(a+b))*‖D‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hh.2 (norm_nonneg D))
      _ ≤ M := by dsimp [M]; linarith
  · intro r hr
    dsimp only [speed, μ]
    apply le_add_of_nonneg_right
    exact mul_nonneg (mul_nonneg hr.1.le (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _))) (directionEnergy_nonneg k y (u r))
  · intro r hr v
    have h := heq r hr v
    rw [inverseTraceGraphBackground_pairing A hA W a b t y k r v (u r)] at h
    have hh := congrArg (fun z : ℂ => (r : ℂ)*z) h
    have hne : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    change inner ℂ (formGraphGrad k t v) (formGraphGrad k t (u r)) +
      (r:ℂ)*inner ℂ v (inverseTraceGraphBackground A hA W a b y k r (u r)) = _
    push_cast at hh
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hne,one_mul,← mul_assoc,
      show (r:ℂ)*(↑(energy r)/(r:ℂ)) = ↑(energy r) by field_simp] at hh
    exact hh
  · intro r hr
    have h := hd r hr
    change HasDerivAt energy ((inner ℂ (u r) (H r (u r))).re +
      r*μ r*(inner ℂ (u r) (D (u r))).re) r
    simp only [hPair,Complex.add_re,Complex.re_ofReal_mul,H₀,inner_axialBackgroundOperator,
      D,directionEnergy_pairing,μ]
    convert h using 1
    simp only [Complex.add_re]
    ring

end PeriodicAcoustic.Class214
