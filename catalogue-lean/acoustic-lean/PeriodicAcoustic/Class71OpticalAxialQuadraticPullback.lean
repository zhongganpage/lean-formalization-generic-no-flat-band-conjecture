import PeriodicAcoustic.Class71OpticalPhaseGradient
import PeriodicAcoustic.Class71WeightedHorizontalForm

/-! The half-density transformation carries the real axial divergence
form to a smooth axial divergence coefficient and a real potential. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class71

attribute [local instance] circleHaarMeasureSpace

def opticalAxialQuadraticPairing (b : C(Cell,ℝ)) (v u : formGraph 0) : ℂ :=
  inner ℂ (opticalAxialMomentum v) (realProfileMul b (opticalAxialMomentum u))

private theorem opticalAxialMomentum_symmetric (v u : formGraph 0) :
    inner ℂ (opticalAxialMomentum v) (formGraphValue 0 u) =
      inner ℂ (formGraphValue 0 v) (opticalAxialMomentum u) := by
  simp only [opticalAxialMomentum,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,formGraphGrad_value_symmetric]

private theorem opticalAxialMixedPairing_cancel
    (l : C(Cell,ℝ)) (hl : ContDiff ℝ ∞ (l ∘ torusProjection)) (v u : formGraph 0) :
    -Complex.I*inner ℂ (opticalAxialMomentum v) (realProfileMul l (formGraphValue 0 u)) +
      Complex.I*inner ℂ (formGraphValue 0 v) (realProfileMul l (opticalAxialMomentum u)) =
    -inner ℂ (formGraphValue 0 v) (realProfileMul (realProfileDerivative l hl 0) (formGraphValue 0 u)) := by
  have h := opticalAxialMomentum_symmetric v (realProfileGraphMul l hl u)
  rw [realProfileGraphMul_value,opticalAxialMomentum_mul_from_phase] at h
  rw [h,inner_add_right,inner_smul_right]
  ring_nf
  simp [Complex.I_sq]

/-- A single weak axial integration by parts removes the real
half-density form's mixed terms. -/
theorem opticalAxialQuadraticPairing_halfDensity_pullback
    {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (J : Cell → ℝ) (hD : ∀ x i, D x i 0 = if i = 0 then J x else 0)
    (hInt : ∀ f : Cell → ℂ, (∫ x, f x) = ∫ x, (J x : ℂ)*f (F x))
    (hF : Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume)
    (g b a l n : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection))
    (hl : ContDiff ℝ ∞ (l ∘ torusProjection))
    (hA : ∀ x, J x*a (F x) = b x*(g x*J x)^2)
    (hL : ∀ x, J x*l (F x) = b x*(g x*J x)*realProfileDerivative g hg 0 x)
    (hN : ∀ x, J x*n (F x) = b x*(realProfileDerivative g hg 0 x)^2)
    (v u : formGraph 0) :
    opticalAxialQuadraticPairing b (opticalHalfDensityPullback P g hg v)
      (opticalHalfDensityPullback P g hg u) =
      opticalAxialQuadraticPairing a v u +
      inner ℂ (formGraphValue 0 v) (realProfileMul n (formGraphValue 0 u)) -
      inner ℂ (formGraphValue 0 v) (realProfileMul (realProfileDerivative l hl 0) (formGraphValue 0 u)) := by
  let V := formGraphValue 0
  let M := opticalAxialMomentum
  let U := opticalHalfDensityPullback P g hg
  let Q := opticalAxialQuadraticPairing a v u
  let N := inner ℂ (V v) (realProfileMul n (V u))
  let T₁ := -Complex.I*inner ℂ (M v) (realProfileMul l (V u))
  let T₂ := Complex.I*inner ℂ (V v) (realProfileMul l (M u))
  have hExpand : opticalAxialQuadraticPairing b (U v) (U u) = Q + N + (T₁ + T₂) := by
    dsimp only [Q,N,T₁,T₂,opticalAxialQuadraticPairing]
    rw [L2.inner_def,L2.inner_def,L2.inner_def,L2.inner_def,L2.inner_def]
    rw [← integral_const_mul,← integral_const_mul]
    have hq := L2.integrable_inner (𝕜 := ℂ) (M v) (realProfileMul a (M u))
    have hn := L2.integrable_inner (𝕜 := ℂ) (V v) (realProfileMul n (V u))
    have ht1 := (L2.integrable_inner (𝕜 := ℂ) (M v) (realProfileMul l (V u))).const_mul (-Complex.I)
    have ht2 := (L2.integrable_inner (𝕜 := ℂ) (V v) (realProfileMul l (M u))).const_mul Complex.I
    rw [← integral_add hq hn,← integral_add ht1 ht2]
    have hAdd := integral_add (hq.add hn) (ht1.add ht2)
    simp only [Pi.add_apply] at hAdd
    rw [← hAdd]
    conv_rhs => rw [hInt]
    apply integral_congr_ae
    filter_upwards [realProfileMul_ae b (M (U u)),
      hF.ae (realProfileMul_ae a (M u)),hF.ae (realProfileMul_ae n (V u)),
      hF.ae (realProfileMul_ae l (V u)),hF.ae (realProfileMul_ae l (M u)),
      opticalHalfDensityPullback_axialMomentum_ae_from_phase P J hD g hg u,
      opticalHalfDensityPullback_axialMomentum_ae_from_phase P J hD g hg v,P.phase_unit]
      with x hB hA' hN' hL1 hL2 hMu hMv hPhase
    change inner ℂ (M (U v) x) (realProfileMul b (M (U u)) x) =
      (J x : ℂ)*((inner ℂ (M v (F x)) (realProfileMul a (M u) (F x)) +
        inner ℂ (V v (F x)) (realProfileMul n (V u) (F x))) +
        (-Complex.I*inner ℂ (M v (F x)) (realProfileMul l (V u) (F x)) +
          Complex.I*inner ℂ (V v (F x)) (realProfileMul l (M u) (F x))))
    change M (U u) x = P.phase x*((g x : ℂ)*(J x : ℂ)*M u (F x) -
      Complex.I*(realProfileDerivative g hg 0 x : ℂ)*V u (F x)) at hMu
    change M (U v) x = P.phase x*((g x : ℂ)*(J x : ℂ)*M v (F x) -
      Complex.I*(realProfileDerivative g hg 0 x : ℂ)*V v (F x)) at hMv
    change realProfileMul a (M u) (F x) = (a (F x) : ℂ)*M u (F x) at hA'
    change realProfileMul n (V u) (F x) = (n (F x) : ℂ)*V u (F x) at hN'
    change realProfileMul l (V u) (F x) = (l (F x) : ℂ)*V u (F x) at hL1
    change realProfileMul l (M u) (F x) = (l (F x) : ℂ)*M u (F x) at hL2
    rw [hB,hA',hN',hL1,hL2,hMu,hMv]
    simp only [RCLike.inner_apply',map_mul,map_sub,Complex.conj_ofReal,Complex.conj_I,neg_mul]
    have haC : (J x : ℂ)*(a (F x) : ℂ) = (b x : ℂ)*((g x : ℂ)*(J x : ℂ))^2 := by
      exact_mod_cast hA x
    have hlC : (J x : ℂ)*(l (F x) : ℂ) = (b x : ℂ)*((g x : ℂ)*(J x : ℂ))*
        (realProfileDerivative g hg 0 x : ℂ) := by exact_mod_cast hL x
    have hnC : (J x : ℂ)*(n (F x) : ℂ) = (b x : ℂ)*(realProfileDerivative g hg 0 x : ℂ)^2 := by
      exact_mod_cast hN x
    let p := conj (M v (F x))
    let q := M u (F x)
    let z := conj (V v (F x))
    let w := V u (F x)
    let A := (J x : ℂ)*(a (F x) : ℂ)
    let L := (J x : ℂ)*(l (F x) : ℂ)
    let N := (J x : ℂ)*(n (F x) : ℂ)
    calc
      _ = (conj (P.phase x)*P.phase x)*(p*q*A+z*w*N+(-Complex.I*(p*w*L)+Complex.I*(z*q*L))) := by
        dsimp only [A,L,N,p,q,z,w]
        rw [haC,hlC,hnC]
        ring_nf
        simp [Complex.I_sq]
      _ = _ := by rw [hPhase]; dsimp only [A,L,N,p,q,z,w]; ring
  rw [hExpand]
  change Q+N+(T₁+T₂) = Q+N-_
  rw [show T₁+T₂ = -inner ℂ (V v) (realProfileMul (realProfileDerivative l hl 0) (V u))
    from opticalAxialMixedPairing_cancel l hl v u,sub_eq_add_neg]

end PeriodicAcoustic.Class71

