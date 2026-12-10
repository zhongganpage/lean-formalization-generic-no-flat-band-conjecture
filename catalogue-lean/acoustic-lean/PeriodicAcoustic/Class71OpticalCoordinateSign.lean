import PeriodicAcoustic.Class71OpticalFourierSign
import PeriodicAcoustic.Class71OpticalSupplyTransfer
import PeriodicAcoustic.VariableScalarConductivity

/-! The unitary optical coordinate change transports the Fourier sign
to the physical weak graph and preserves stationary multipliers. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class43 Class66

attribute [local instance] circleHaarMeasureSpace

private theorem opticalFormValue_injective : Function.Injective (formGraphValue 0) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,huv,sub_self]

theorem exists_opticalHalfDensityGraphEquiv {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (g : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection)) (hgpos : ∀ x, 0 < g x) :
    ∃ U : formGraph 0 ≃L[ℂ] formGraph 0, ∀ u, U u = opticalHalfDensityPullback P g hg u := by
  have hs := realComplexProfile_smooth g hg
  obtain ⟨L,hL⟩ := exists_smoothGraphMultiplier 0 (realComplexProfile g) hs
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    g.continuous.continuousOn
  have hC := physical_scalar_coercive g (realProfileMul g) (realProfileMul_ae g) (g x₀)
    (Eventually.of_forall (fun x => hmin (mem_univ x)))
  have hBij := graphMultiplier_bijective hL (hgpos x₀) hC
  let LG := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hBij.1)
    (LinearMap.range_eq_top.mpr hBij.2)
  refine ⟨(opticalRawPullback P).trans LG,fun u => ?_⟩
  apply opticalFormValue_injective
  change formGraphValue 0 (L (opticalRawPullback P u)) =
    formGraphValue 0 (realProfileGraphMul g hg (opticalRawPullback P u))
  exact (hL.value _).trans (realProfileGraphMul_value g hg _).symm

theorem opticalHalfDensityL2_inner {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (J : Cell → ℝ) (g : C(Cell,ℝ)) (hgJ : ∀ x, g x ^ 2 = J x)
    (hInt : ∀ f : Cell → ℂ, (∫ x, f x) = ∫ x, (J x : ℂ)*f (F x))
    (U : CellL2 ≃L[ℂ] CellL2)
    (hU : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell),
      U u x = P.phase x * (g x : ℂ) * u (F x))
    (v u : CellL2) : inner ℂ (U v) (U u) = inner ℂ v u := by
  rw [L2.inner_def,L2.inner_def]
  conv_rhs => rw [hInt]
  apply integral_congr_ae
  filter_upwards [hU v,hU u,P.phase_unit] with x hx hy hZ
  rw [hx,hy]
  simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  have hJ : (g x : ℂ)^2 = (J x : ℂ) := by exact_mod_cast hgJ x
  calc
    _ = (conj (P.phase x)*P.phase x)*(g x : ℂ)^2*(u (F x)*conj (v (F x))) := by ring
    _ = _ := by rw [hZ,hJ]; ring

private theorem opticalStationaryL2_intertwines {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (g : C(Cell,ℝ)) (hF : Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume)
    (U : CellL2 ≃L[ℂ] CellL2)
    (hU : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell),
      U u x = P.phase x * (g x : ℂ) * u (F x))
    (a a' : C(Cell,ℝ)) (ha : ∀ x, a x = a' (F x)) (f : CellL2) :
    U (realProfileMul a' f) = realProfileMul a (U f) := by
  apply Lp.ext
  filter_upwards [hU (realProfileMul a' f),hU f,realProfileMul_ae a (U f),
    hF.ae (realProfileMul_ae a' f)] with x h1 h2 h3 h4
  change realProfileMul a' f (F x) = (a' (F x) : ℂ)*f (F x) at h4
  rw [h1,h3,h2,h4,ha]
  ring

def opticalConjugatedSign (U : CellL2 ≃L[ℂ] CellL2) : CellL2 →L[ℂ] CellL2 :=
  U.toContinuousLinearMap.comp (opticalFourierSignL2.comp U.symm.toContinuousLinearMap)

def opticalConjugatedSignGraph (U : formGraph 0 ≃L[ℂ] formGraph 0) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  U.toContinuousLinearMap.comp (opticalFourierSignGraph.comp U.symm.toContinuousLinearMap)

theorem opticalConjugatedSign_apply_equiv (U : CellL2 ≃L[ℂ] CellL2) (f : CellL2) :
    opticalConjugatedSign U (U f) = U (opticalFourierSignL2 f) := by
  simp only [opticalConjugatedSign,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem opticalConjugatedSignGraph_apply_equiv (U : formGraph 0 ≃L[ℂ] formGraph 0)
    (u : formGraph 0) :
    opticalConjugatedSignGraph U (U u) = U (matchedAxialGraphSign (1/2) u) := by
  simp only [opticalConjugatedSignGraph,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply,opticalFourierSignGraph_apply]

theorem opticalConjugatedSign_isSymmetric (U : CellL2 ≃L[ℂ] CellL2)
    (hU : ∀ v u, inner ℂ (U v) (U u) = inner ℂ v u) :
    (opticalConjugatedSign U).toLinearMap.IsSymmetric := by
  intro v u
  obtain ⟨f,rfl⟩ := U.surjective v
  obtain ⟨g,rfl⟩ := U.surjective u
  change inner ℂ (opticalConjugatedSign U (U f)) (U g) =
    inner ℂ (U f) (opticalConjugatedSign U (U g))
  rw [opticalConjugatedSign_apply_equiv,opticalConjugatedSign_apply_equiv,hU,hU]
  exact opticalFourierSignL2_isSymmetric f g

theorem opticalConjugatedSign_norm (U : CellL2 ≃L[ℂ] CellL2)
    (hU : ∀ v u, inner ℂ (U v) (U u) = inner ℂ v u) (f : CellL2) :
    ‖opticalConjugatedSign U f‖ = ‖f‖ := by
  have h (u : CellL2) : ‖U u‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),hU]
  obtain ⟨g,rfl⟩ := U.surjective f
  rw [opticalConjugatedSign_apply_equiv,h,h,opticalFourierSignL2_norm]

theorem opticalConjugatedSign_matches_value (U : CellL2 ≃L[ℂ] CellL2)
    (UG : formGraph 0 ≃L[ℂ] formGraph 0)
    (hU : ∀ u, formGraphValue 0 (UG u) = U (formGraphValue 0 u)) (u : formGraph 0) :
    formGraphValue 0 (opticalConjugatedSignGraph UG u) = opticalConjugatedSign U (formGraphValue 0 u) := by
  obtain ⟨v,rfl⟩ := UG.surjective u
  rw [opticalConjugatedSignGraph_apply_equiv,hU,hU,opticalFourierSign_matches_value,
    opticalConjugatedSign_apply_equiv]

theorem opticalHalfDensityGraphEquiv_matches_value {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (g : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection))
    (U : CellL2 ≃L[ℂ] CellL2) (UG : formGraph 0 ≃L[ℂ] formGraph 0)
    (hU : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell),
      U u x = P.phase x * (g x : ℂ) * u (F x))
    (hUG : ∀ u, UG u = opticalHalfDensityPullback P g hg u) (u : formGraph 0) :
    formGraphValue 0 (UG u) = U (formGraphValue 0 u) := by
  rw [hUG]
  apply Lp.ext
  filter_upwards [opticalHalfDensityPullback_value_ae P g hg u,hU (formGraphValue 0 u)] with x hx hy
  exact hx.trans hy.symm

private theorem opticalSignCoeff_ext {f g : CellL2}
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem opticalSign_axialProjection (f : CellL2) (j : ℤ) :
    axialL2Projection j (opticalFourierSignL2 f) =
      (Class60.axialMomentumSign (1/2) j : ℂ) • axialL2Projection j f := by
  apply opticalSignCoeff_ext
  intro n
  simp_rw [← coefficientCLM_apply]
  rw [map_smul]
  simp only [coefficientCLM_apply,axialL2Projection_coeff,opticalFourierSignL2_coeff,smul_eq_mul]
  by_cases hn : n 0 = j <;> simp [hn]

theorem opticalFourierSign_commutes_stationary (a : C(Cell,ℝ)) (ha : AxiallyStationary a)
    (f : CellL2) : opticalFourierSignL2 (realProfileMul a f) = realProfileMul a (opticalFourierSignL2 f) := by
  apply opticalSignCoeff_ext
  intro n
  let j := n 0
  have comm (v : CellL2) := realProfileMul_commutes_axialProjection a ha j v
  have hProj : axialL2Projection j (opticalFourierSignL2 (realProfileMul a f)) =
      axialL2Projection j (realProfileMul a (opticalFourierSignL2 f)) := by
    rw [opticalSign_axialProjection,← comm f,← comm (opticalFourierSignL2 f),
      opticalSign_axialProjection,map_smul]
  simpa only [j,axialL2Projection_coeff,ite_true] using congrArg (fun u : CellL2 => mFourierCoeff u n) hProj

theorem opticalConjugatedSign_commutes_stationary {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (g : C(Cell,ℝ)) (hF : Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume)
    (U : CellL2 ≃L[ℂ] CellL2)
    (hU : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell),
      U u x = P.phase x * (g x : ℂ) * u (F x))
    (a a' : C(Cell,ℝ)) (ha : ∀ x, a x = a' (F x)) (ha' : AxiallyStationary a') (f : CellL2) :
    opticalConjugatedSign U (realProfileMul a f) = realProfileMul a (opticalConjugatedSign U f) := by
  obtain ⟨v,rfl⟩ := U.surjective f
  have hc := opticalStationaryL2_intertwines P g hF U hU a a' ha
  rw [← hc v,opticalConjugatedSign_apply_equiv,opticalFourierSign_commutes_stationary a' ha',
    hc,opticalConjugatedSign_apply_equiv]

theorem opticalConjugatedSignGraph_axialSupply {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (J : Cell → ℝ) (hD : ∀ x i, D x i 0 = if i = 0 then J x else 0)
    (hInt : ∀ f : Cell → ℂ, (∫ x, f x) = ∫ x, (J x : ℂ)*f (F x))
    (hF : Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume)
    (g b bbar bbar' : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection))
    (hgJ : ∀ x, g x ^ 2 = J x) (hbJ : ∀ x, b x * J x = bbar' (F x))
    (hbar : ∀ x, bbar x = bbar' (F x))
    (hbar' : AxiallyStationary bbar') (hpos : ∀ x, 0 ≤ bbar' x)
    (UG : formGraph 0 ≃L[ℂ] formGraph 0)
    (hUG : ∀ u, UG u = opticalHalfDensityPullback P g hg u) (u : formGraph 0) :
    2*Real.pi*opticalWeightedMass bbar (formGraphValue 0 u) ≤
      (opticalAxialTransportPairing b (opticalConjugatedSignGraph UG u) u).re := by
  have hSurj : Function.Surjective (opticalHalfDensityPullback P g hg) := by
    intro v
    obtain ⟨w,hw⟩ := UG.surjective v
    exact ⟨w,(hUG w).symm.trans hw⟩
  have hCov (v : formGraph 0) : opticalConjugatedSignGraph UG (opticalHalfDensityPullback P g hg v) =
      opticalHalfDensityPullback P g hg (matchedAxialGraphSign (1/2) v) := by
    simpa only [hUG] using opticalConjugatedSignGraph_apply_equiv UG v
  exact opticalAxialSupply_of_conjugateSign P J hD hInt hF g b bbar bbar' hg hgJ hbJ hbar hbar'
    hpos (opticalConjugatedSignGraph UG) hSurj hCov u

end PeriodicAcoustic.Class71

