import PeriodicAcoustic.FlatEigenEquivalence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Changes of linear coordinates on the physical graph. The two
coefficients may use distinct markings of their period lattices after
passing to a finite cover. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal InnerProductSpace BigOperators

namespace PeriodicAcoustic

abbrev EuclideanLinearChart := Phase ≃L[ℝ] Phase

namespace EuclideanLinearChart

def volumeRatio (J : EuclideanLinearChart) : ℝ :=
  |(LinearMap.det J.toLinearEquiv.toLinearMap)⁻¹|

theorem volumeRatio_pos (J : EuclideanLinearChart) : 0 < J.volumeRatio :=
  abs_pos.mpr (inv_ne_zero J.toLinearEquiv.isUnit_det'.ne_zero)

theorem map_volume (J : EuclideanLinearChart) :
    Measure.map J volume = ENNReal.ofReal J.volumeRatio • (volume : Measure Phase) :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Phase)
    J.toLinearEquiv.isUnit_det'.ne_zero

theorem quasiMeasurePreserving (J : EuclideanLinearChart) :
    Measure.QuasiMeasurePreserving J (volume : Measure Phase) volume := by
  refine ⟨J.continuous.measurable,?_⟩
  rw [J.map_volume]
  exact (Measure.AbsolutelyContinuous.refl volume).smul_left _

private theorem comp_memLp (J : EuclideanLinearChart) (f : WholeSpaceL2) :
    MemLp (fun x => f (J x)) 2 (volume : Measure Phase) :=
  ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    ⟨J.continuous.measurable,J.map_volume⟩

def compL2 (J : EuclideanLinearChart) (f : WholeSpaceL2) : WholeSpaceL2 :=
  (J.comp_memLp f).toLp _

theorem compL2_ae (J : EuclideanLinearChart) (f : WholeSpaceL2) :
    ∀ᵐ x ∂(volume : Measure Phase), J.compL2 f x = f (J x) := (J.comp_memLp f).coeFn_toLp

theorem compL2_inner (J : EuclideanLinearChart) (f g : WholeSpaceL2) :
    inner ℂ (J.compL2 f) (J.compL2 g) = (J.volumeRatio : ℂ) * inner ℂ f g := by
  let h (x : Phase) := inner ℂ (f x) (g x)
  have hi :(∫ x : Phase, h (J x)) = (J.volumeRatio : ℂ) * ∫ x : Phase, h x := by
    let mp : MeasurePreserving J (volume : Measure Phase)
        (ENNReal.ofReal J.volumeRatio • volume) := ⟨J.continuous.measurable,J.map_volume⟩
    rw [mp.integral_comp J.toHomeomorph.measurableEmbedding, integral_smul_measure,
      ENNReal.toReal_ofReal J.volumeRatio_pos.le, Complex.real_smul]
  rw [L2.inner_def,L2.inner_def,← hi]
  apply integral_congr_ae
  filter_upwards [J.compL2_ae f,J.compL2_ae g] with x hf hg
  dsimp [h]
  rw [hf,hg]

private def compL2Linear (J : EuclideanLinearChart) : WholeSpaceL2 →ₗ[ℂ] WholeSpaceL2 where
  toFun := J.compL2
  map_add' f g := by
    apply Lp.ext
    filter_upwards [J.compL2_ae (f+g), J.compL2_ae f, J.compL2_ae g,
      J.quasiMeasurePreserving.ae (Lp.coeFn_add f g), Lp.coeFn_add (J.compL2 f) (J.compL2 g)]
      with x hfg hf hg hadd hsum
    rw [hfg,hadd,hsum]
    change f (J x) + g (J x) = J.compL2 f x + J.compL2 g x
    rw [hf,hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [J.compL2_ae (c • f), J.compL2_ae f,
      J.quasiMeasurePreserving.ae (Lp.coeFn_smul c f), Lp.coeFn_smul c (J.compL2 f)]
      with x hcf hf hsmul hsum
    change J.compL2 (c • f) x = (c • J.compL2 f) x
    rw [hcf,hsmul,hsum]
    change c • f (J x) = c • J.compL2 f x
    rw [hf]

def compL2L (J : EuclideanLinearChart) : WholeSpaceL2 →L[ℂ] WholeSpaceL2 :=
  J.compL2Linear.mkContinuous (Real.sqrt J.volumeRatio) (fun f => by
    change ‖J.compL2 f‖ ≤ Real.sqrt J.volumeRatio * ‖f‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), J.compL2_inner, mul_pow,Real.sq_sqrt J.volumeRatio_pos.le]
    change ((J.volumeRatio : ℂ) * inner ℂ f f).re ≤ J.volumeRatio * ‖f‖ ^ 2
    rw [Complex.re_ofReal_mul]
    change J.volumeRatio * RCLike.re (inner ℂ f f) ≤ J.volumeRatio * ‖f‖ ^ 2
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)])

@[simp] theorem compL2L_apply (J : EuclideanLinearChart) (f : WholeSpaceL2) :
    J.compL2L f = J.compL2 f := rfl

theorem compL2_leftInverse (J : EuclideanLinearChart) :
    Function.LeftInverse (compL2 J.symm) J.compL2 := by
  intro f
  apply Lp.ext
  filter_upwards [compL2_ae J.symm (J.compL2 f),
    (quasiMeasurePreserving J.symm).ae (J.compL2_ae f)] with x h₁ h₂
  exact h₁.trans (h₂.trans (congrArg f (J.apply_symm_apply x)))

/-- In the pullback, each source momentum uses a column of the derivative. -/
def compData (J : EuclideanLinearChart) : WholeSpaceFormData →L[ℂ] WholeSpaceFormData :=
  ContinuousLinearMap.pi fun l =>
    l.elim (J.compL2L.comp (ContinuousLinearMap.proj none)) fun j =>
      ∑ i : Fin 3, (J (coordinateUnit j) i : ℂ) •
        (J.compL2L.comp (ContinuousLinearMap.proj (some i)))

@[simp] theorem compData_value (J : EuclideanLinearChart) (u : WholeSpaceFormData) :
    J.compData u none = J.compL2 (u none) := rfl

theorem compData_gradient (J : EuclideanLinearChart) (u : WholeSpaceFormData) (j : Fin 3) :
    J.compData u (some j) =
      ∑ i : Fin 3, (J (coordinateUnit j) i : ℂ) • J.compL2 (u (some i)) := by
  change (∑ i : Fin 3, (J (coordinateUnit j) i : ℂ) •
    (J.compL2L.comp (ContinuousLinearMap.proj (some i)))) u = _
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    compL2L_apply]

private theorem basis_expand (x : Phase) : x = ∑ i, x i • coordinateUnit i := by
  funext j
  simp [coordinateUnit,Finset.sum_apply,Pi.single_apply]

theorem momentum_comp (J : EuclideanLinearChart) (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u)
    (x : Phase) (j : Fin 3) :
    wholeSpaceMomentumValue j (u ∘ J) x =
      ∑ i : Fin 3, (J (coordinateUnit j) i : ℂ) * wholeSpaceMomentumValue i u (J x) := by
  have hd := ((hu.differentiable (by norm_num) (J x)).hasFDerivAt.comp x
    J.toContinuousLinearMap.hasFDerivAt).fderiv
  unfold wholeSpaceMomentumValue
  rw [hd,ContinuousLinearMap.comp_apply]
  change -Complex.I * fderiv ℝ u (J x) (J (coordinateUnit j)) = _
  conv_lhs => rw [basis_expand (J (coordinateUnit j))]
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Complex.real_smul]
  ring

theorem compData_core (J : EuclideanLinearChart) (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) :
    J.compData (wholeSpaceCoreGraphData u hu hs) =
      wholeSpaceCoreGraphData (u ∘ J) (hu.comp J.toContinuousLinearMap.contDiff)
        (hs.comp_homeomorph J.toHomeomorph) := by
  let F := wholeSpaceCoreGraphData u hu hs
  let T := wholeSpaceCoreGraphData (u ∘ J) (hu.comp J.toContinuousLinearMap.contDiff)
    (hs.comp_homeomorph J.toHomeomorph)
  have hF (j : BlochFormIndex) :
      ∀ᵐ x ∂(volume : Measure Phase), J.compL2 (F j) x =
        j.elim (u (J x)) (fun i => wholeSpaceMomentumValue i u (J x)) := by
    filter_upwards [J.compL2_ae (F j),
      J.quasiMeasurePreserving.ae (wholeSpaceCoreGraphData_ae u hu hs j)] with x hx hy
    exact hx.trans (by cases j <;> exact hy)
  have hT (j : BlochFormIndex) :
      ∀ᵐ x ∂(volume : Measure Phase), T j x =
        j.elim (u (J x)) (fun i => wholeSpaceMomentumValue i (u ∘ J) x) := by
    cases j <;> exact wholeSpaceCoreGraphData_ae _ _ _ _
  change J.compData F = T
  funext l
  cases l with
  | none =>
    rw [compData_value]
    apply Lp.ext
    filter_upwards [hF none,hT none] with x hx hy
    exact hx.trans hy.symm
  | some j =>
    rw [compData_gradient]
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin 3 => (J (coordinateUnit j) i : ℂ) • J.compL2 (F (some i))),
      ae_all_iff.mpr (fun i : Fin 3 => Lp.coeFn_smul (J (coordinateUnit j) i : ℂ) (J.compL2 (F (some i)))),
      ae_all_iff.mpr (fun i : Fin 3 => hF (some i)),hT (some j)] with x hsum hsmul hf ht
    simp only [hsum,Finset.sum_apply,hsmul,Pi.smul_apply,hf,Option.elim_some,smul_eq_mul,ht]
    exact (J.momentum_comp u hu x j).symm

/-- The physical change of coordinates maps the closed Sobolev graph into
itself. No assumption about the arithmetic marking of the chart is used. -/
theorem compData_mem_closedForm (J : EuclideanLinearChart)
    {u : WholeSpaceFormData} (hu : u ∈ wholeSpaceClosedForm) :
    J.compData u ∈ wholeSpaceClosedForm := by
  unfold wholeSpaceClosedForm at hu ⊢
  apply Set.MapsTo.closure (f := J.compData) _ J.compData.continuous hu
  rintro F ⟨f,hf,hs,rfl⟩
  exact ⟨f ∘ J,hf.comp J.toContinuousLinearMap.contDiff,hs.comp_homeomorph J.toHomeomorph,
    J.compData_core f hf hs⟩

end EuclideanLinearChart

end PeriodicAcoustic
