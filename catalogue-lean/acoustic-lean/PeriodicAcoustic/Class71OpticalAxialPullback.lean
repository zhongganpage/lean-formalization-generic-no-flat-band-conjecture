import PeriodicAcoustic.Class71WeightedSignThreshold
import PeriodicAcoustic.DisplacementCharacters

/-! The harmonic axial coordinate with its half-density conjugates
the exact first-order axial anticommutator. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace Matrix

namespace PeriodicAcoustic.Class71

open Class69

attribute [local instance] circleHaarMeasureSpace

def opticalHalfPeriodPhase : Phase := ![Real.pi,0,0]

def opticalRawPullback {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase) :
    formGraph 0 ≃L[ℂ] formGraph 0 :=
  (formGraphShift 0 opticalHalfPeriodPhase).trans
    (P.map.trans (formGraphShift opticalHalfPeriodPhase 0))

private theorem opticalRawPullback_value_ae {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (u : formGraph 0) :
    ∀ᵐ x ∂(volume : Measure Cell),
      formGraphValue 0 (opticalRawPullback P u) x = P.phase x * formGraphValue 0 u (F x) := by
  simpa only [opticalRawPullback, ContinuousLinearEquiv.trans_apply,formGraphValue_shift]
    using P.value_ae (formGraphShift 0 opticalHalfPeriodPhase u)

private theorem opticalRawPullback_axialMomentum_ae {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (J : Cell → ℝ) (hD : ∀ x i, D x i 0 = if i = 0 then J x else 0)
    (u : formGraph 0) :
    ∀ᵐ x ∂(volume : Measure Cell),
      opticalAxialMomentum (opticalRawPullback P u) x =
        P.phase x * (J x : ℂ) * opticalAxialMomentum u (F x) := by
  have hM (v : formGraph 0) :
      formGraphGrad opticalHalfPeriodPhase 0 (formGraphShift 0 opticalHalfPeriodPhase v) =
        opticalAxialMomentum v := by
    rw [formGraphGrad_shift]
    simp only [Pi.zero_apply,sub_zero,opticalHalfPeriodPhase,Matrix.cons_val_zero,
      opticalAxialMomentum]
  have hM' (v : formGraph opticalHalfPeriodPhase) :
      opticalAxialMomentum (formGraphShift opticalHalfPeriodPhase 0 v) =
        formGraphGrad opticalHalfPeriodPhase 0 v := by
    rw [← hM]
    have he : formGraphShift 0 opticalHalfPeriodPhase (formGraphShift opticalHalfPeriodPhase 0 v) = v :=
      (formGraphShift opticalHalfPeriodPhase 0).symm_apply_apply v
    rw [he]
  filter_upwards [P.grad_ae (formGraphShift 0 opticalHalfPeriodPhase u) 0] with x hx
  have hSum :
      (∑ i, (D x i 0 : ℂ)*formGraphGrad opticalHalfPeriodPhase i
        (formGraphShift 0 opticalHalfPeriodPhase u) (F x)) =
        (J x : ℂ)*opticalAxialMomentum u (F x) := by
    rw [Finset.sum_eq_single 0]
    · simp only [hD,ite_true,hM]
    · intro i _ hi
      simp only [hD,ite_eq_right hi,Complex.ofReal_zero,zero_mul]
    · simp
  change opticalAxialMomentum
      (formGraphShift opticalHalfPeriodPhase 0 (P.map (formGraphShift 0 opticalHalfPeriodPhase u))) x = _
  rw [hM',hx,hSum,mul_assoc]

def opticalHalfDensityPullback {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (g : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection))
    (u : formGraph 0) : formGraph 0 :=
  realProfileGraphMul g hg (opticalRawPullback P u)

theorem opticalHalfDensityPullback_value_ae {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (g : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection)) (u : formGraph 0) :
    ∀ᵐ x ∂(volume : Measure Cell), formGraphValue 0 (opticalHalfDensityPullback P g hg u) x =
      P.phase x * (g x : ℂ) * formGraphValue 0 u (F x) := by
  change ∀ᵐ x ∂(volume : Measure Cell), formGraphValue 0 (realProfileGraphMul g hg
    (opticalRawPullback P u)) x = _
  rw [realProfileGraphMul_value]
  filter_upwards [realProfileMul_ae g (formGraphValue 0 (opticalRawPullback P u)),
    opticalRawPullback_value_ae P u] with x hx hy
  rw [hx,hy]
  ring

private theorem opticalAxialMomentum_mul (g : C(Cell,ℝ))
    (hg : ContDiff ℝ ∞ (g ∘ torusProjection)) (u : formGraph 0) :
    opticalAxialMomentum (realProfileGraphMul g hg u) =
      realProfileMul g (opticalAxialMomentum u) +
      (-Complex.I) • realProfileMul (realProfileDerivative g hg 0) (formGraphValue 0 u) := by
  simp only [opticalAxialMomentum,realProfileGraphMul_grad,realProfileGraphMul_value,map_add,map_smul]
  abel

private theorem opticalHalfDensityPullback_axialMomentum_ae {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (J : Cell → ℝ) (hD : ∀ x i, D x i 0 = if i = 0 then J x else 0)
    (g : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection)) (u : formGraph 0) :
    ∀ᵐ x ∂(volume : Measure Cell), opticalAxialMomentum (opticalHalfDensityPullback P g hg u) x =
      P.phase x * ((g x : ℂ) * (J x : ℂ) * opticalAxialMomentum u (F x) -
        Complex.I * (realProfileDerivative g hg 0 x : ℂ) * formGraphValue 0 u (F x)) := by
  let a := opticalAxialMomentum (opticalRawPullback P u)
  let v := formGraphValue 0 (opticalRawPullback P u)
  let p := realProfileDerivative g hg 0
  change ∀ᵐ x ∂(volume : Measure Cell),
    opticalAxialMomentum (realProfileGraphMul g hg (opticalRawPullback P u)) x = _
  rw [opticalAxialMomentum_mul]
  filter_upwards [Lp.coeFn_add (realProfileMul g a) ((-Complex.I) • realProfileMul p v),
    Lp.coeFn_smul (-Complex.I) (realProfileMul p v),realProfileMul_ae g a,realProfileMul_ae p v,
    opticalRawPullback_axialMomentum_ae P J hD u,opticalRawPullback_value_ae P u]
    with x hAdd hMul hgx hpx hAx hV
  change (realProfileMul g a + (-Complex.I) • realProfileMul p v) x = _
  change a x = _ at hAx
  change v x = _ at hV
  rw [hAdd,Pi.add_apply,hMul,Pi.smul_apply,smul_eq_mul,hgx,hpx,hAx,hV]
  ring

/-- In optical coordinates the half-density derivative cancels from
the signed first-order axial transport, including the Bloch phase. -/
theorem opticalAxialTransportPairing_halfDensity_pullback
    {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (J : Cell → ℝ) (hD : ∀ x i, D x i 0 = if i = 0 then J x else 0)
    (hInt : ∀ f : Cell → ℂ, (∫ x, f x) = ∫ x, (J x : ℂ)*f (F x))
    (hF : Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume)
    (g b bbar : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection))
    (hgJ : ∀ x, (g x)^2 = J x) (hbJ : ∀ x, b x*J x = bbar (F x))
    (v u : formGraph 0) :
    opticalAxialTransportPairing b (opticalHalfDensityPullback P g hg v)
      (opticalHalfDensityPullback P g hg u) =
      opticalAxialTransportPairing bbar v u := by
  let V := formGraphValue 0
  let M := opticalAxialMomentum
  let U := opticalHalfDensityPullback P g hg
  unfold opticalAxialTransportPairing
  rw [L2.inner_def,L2.inner_def,L2.inner_def,L2.inner_def,
    ← integral_add (L2.integrable_inner (M (U v)) (realProfileMul b (V (U u))))
      (L2.integrable_inner (V (U v)) (realProfileMul b (M (U u))))]
  rw [← integral_add (L2.integrable_inner (M v) (realProfileMul bbar (V u)))
    (L2.integrable_inner (V v) (realProfileMul bbar (M u)))]
  conv_rhs => rw [hInt]
  apply integral_congr_ae
  filter_upwards [realProfileMul_ae b (V (U u)),realProfileMul_ae b (M (U u)),
    hF.ae (realProfileMul_ae bbar (V u)),hF.ae (realProfileMul_ae bbar (M u)),
    opticalHalfDensityPullback_value_ae P g hg u,opticalHalfDensityPullback_value_ae P g hg v,
    opticalHalfDensityPullback_axialMomentum_ae P J hD g hg u,
    opticalHalfDensityPullback_axialMomentum_ae P J hD g hg v,P.phase_unit]
    with x hB₁ hB₂ hBar₁ hBar₂ hVu hVv hMu hMv hPhase
  change (inner ℂ (M (U v) x) (realProfileMul b (V (U u)) x) +
      inner ℂ (V (U v) x) (realProfileMul b (M (U u)) x)) =
    (J x : ℂ) * (inner ℂ (M v (F x)) (realProfileMul bbar (V u) (F x)) +
      inner ℂ (V v (F x)) (realProfileMul bbar (M u) (F x)))
  change V (U u) x = _ at hVu
  change V (U v) x = _ at hVv
  change M (U u) x = _ at hMu
  change M (U v) x = _ at hMv
  change realProfileMul bbar (V u) (F x) = (bbar (F x) : ℂ)*V u (F x) at hBar₁
  change realProfileMul bbar (M u) (F x) = (bbar (F x) : ℂ)*M u (F x) at hBar₂
  rw [hB₁,hB₂,hBar₁,hBar₂,hVu,hVv,hMu,hMv]
  simp only [RCLike.inner_apply',map_mul,map_sub,Complex.conj_ofReal,Complex.conj_I,neg_mul]
  have hG : (g x : ℂ)^2 = (J x : ℂ) := by exact_mod_cast hgJ x
  have hB : (b x : ℂ)*(J x : ℂ) = (bbar (F x) : ℂ) := by exact_mod_cast hbJ x
  calc
    _ = (conj (P.phase x)*P.phase x)*(g x : ℂ)^2*((b x : ℂ)*(J x : ℂ))*
        (conj (M v (F x))*V u (F x)+conj (V v (F x))*M u (F x)) := by ring
    _ = _ := by rw [hPhase,hG,hB]; ring

end PeriodicAcoustic.Class71
