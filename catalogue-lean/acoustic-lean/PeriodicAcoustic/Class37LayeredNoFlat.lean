import PeriodicAcoustic.Class37LayeredPhysicalModel
import PeriodicAcoustic.Class37LaboratoryShearFourier
import PeriodicAcoustic.Class37QuantitativeStiffness

/-! The physical layered Class 37. Positivity of the transverse Schur
coefficient gives both the thin-band bound and the quantitative central
radius, with no independent transverse spectral premise. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace Matrix

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43

attribute [local instance] circleHaarMeasureSpace

theorem continuous_of_smooth_circle {f : UnitAddCircle → ℝ}
    (hf : ContDiff ℝ ∞ (fun t : ℝ => f (t : UnitAddCircle))) : Continuous f :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hf.continuous

/-- Continuity of the three circle profiles gives continuity of all four
transverse tensor entries. -/
theorem layeredTransverseMatrix_continuous (B J F : UnitAddCircle → ℝ)
    (hB : Continuous B) (hJ : Continuous J) (hF : Continuous F) :
    ∀ i j, Continuous (fun y => layeredTransverseMatrix B J F y i j) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact hB.comp (continuous_apply 1)
  · exact hJ.comp (continuous_apply 1)
  · exact hJ.comp (continuous_apply 1)
  · exact hF.comp (continuous_apply 1)

/-- The pointwise layered transverse matrix is symmetric. -/
theorem layeredTransverseMatrix_symmetric (B J F : UnitAddCircle → ℝ) :
    ∀ y i j, layeredTransverseMatrix B J F y i j = layeredTransverseMatrix B J F y j i := by
  intro _ i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Positivity of the last entry and of its scalar Schur complement
is precisely the usual completed-square positivity condition. -/
theorem layeredTransverseMatrix_positive (B J F : UnitAddCircle → ℝ)
    (hF : ∀ z, 0 < F z) (hA : ∀ z, 0 < layeredPerpendicularConductivity B J F z) :
    ∀ y (u : TransversePhase), u ≠ 0 →
      0 < ∑ i, ∑ j, layeredTransverseMatrix B J F y i j*(u i*u j) := by
  intro y u hu
  have hsum : (∑ i, ∑ j, layeredTransverseMatrix B J F y i j*(u i*u j)) =
      layeredPerpendicularConductivity B J F (y 1)*u 0^2 +
        F (y 1)*(u 1+(J (y 1)/F (y 1))*u 0)^2 := by
    simp [Fin.sum_univ_two,layeredTransverseMatrix,layeredPerpendicularConductivity]
    field_simp [(hF (y 1)).ne']
    ring
  rw [hsum]
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      funext i
      fin_cases i <;> assumption
    simp only [h0,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add]
    exact mul_pos (hF (y 1)) (sq_pos_of_ne_zero h1)
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (hA (y 1)) (sq_pos_of_ne_zero h0)) (mul_nonneg (hF (y 1)).le (sq_nonneg _))

/-- The two scalar inequalities characterize pointwise positive
definiteness of the literal layered matrix. -/
theorem layeredTransverseMatrix_positive_iff (B J F : UnitAddCircle → ℝ) :
    (∀ y (u : TransversePhase), u ≠ 0 →
      0 < ∑ i, ∑ j, layeredTransverseMatrix B J F y i j*(u i*u j)) ↔
    (∀ z, 0 < F z) ∧ (∀ z, 0 < layeredPerpendicularConductivity B J F z) := by
  refine ⟨?_,fun ⟨hF,hA⟩ => layeredTransverseMatrix_positive B J F hF hA⟩
  intro hpos
  have hF (z : UnitAddCircle) : 0 < F z := by
    have htest : (![0,1] : TransversePhase) ≠ 0 := by
      intro h
      have hh := congrFun h 1
      norm_num at hh
    simpa [layeredTransverseMatrix,Fin.sum_univ_two] using hpos (fun _ => z) ![0,1] htest
  refine ⟨hF,fun z => ?_⟩
  have htest : (![1,-J z/F z] : TransversePhase) ≠ 0 := by
    intro h
    have hh := congrFun h 0
    norm_num at hh
  have h := hpos (fun _ => z) ![1,-J z/F z] htest
  have he : (∑ i, ∑ j, layeredTransverseMatrix B J F (fun _ => z) i j *
      ((![1,-J z/F z] : TransversePhase) i * (![1,-J z/F z] : TransversePhase) j)) =
      layeredPerpendicularConductivity B J F z := by
    simp [layeredTransverseMatrix,layeredPerpendicularConductivity,Fin.sum_univ_two]
    field_simp [(hF z).ne']
    ring
  exact he ▸ h

/-- Smooth positive layered matrices satisfy the uniform thin-band
hypothesis and have a common inverse-square central omission radius. -/
theorem layeredTransverseMatrix_uniformThinBand_and_centralGap (B J F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun t : ℝ => J (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) (hApos : ∀ z, 0 < layeredPerpendicularConductivity B J F z) :
    let hG := layeredTransverseMatrix_continuous B J F (continuous_of_smooth_circle hB)
      (continuous_of_smooth_circle hJ) (continuous_of_smooth_circle hF)
    UniformTransverseThinBand (layeredTransverseMatrix B J F) ∧
      ∃ γ > 0, ∀ (N : ℕ) (slope : TransversePhase) (E : ℝ),
        ∃ phase ∈ transversePhaseBox (2*Real.pi),
          CentralReferenceWeakGap (layeredTransverseMatrix B J F) hG N phase slope E (γ/((N : ℝ)+1)^2) := by
  let G := layeredTransverseMatrix B J F
  let A := layeredPerpendicularConductivity B J F
  have hAc : Continuous A :=
    (continuous_of_smooth_circle hB).sub (((continuous_of_smooth_circle hJ).pow 2).div
      (continuous_of_smooth_circle hF) (fun t => (hFpos t).ne'))
  obtain ⟨z₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set UnitAddCircle).Nonempty)
    hAc.continuousOn
  obtain ⟨z₁,_,hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set UnitAddCircle).Nonempty)
    hAc.continuousOn
  obtain ⟨a,V,ha,hV,hlo,hhi,hν,hmodel⟩ := exists_layeredChannelModel_of_smooth B J F hB hJ hF hFpos
  have hlo' : ∀ z, A z₀ ≤ a z := hlo (A z₀) (fun _ => hmin (mem_univ _))
  have hhi' : ∀ z, a z ≤ A z₁ := hhi (A z₁) (fun _ => hmax (mem_univ _))
  exact layeredChannelModel_uniformThinBand_and_centralGap G _
    (layeredTransverseMatrix_symmetric B J F) (layeredTransverseMatrix_positive B J F hFpos hApos)
    fourierBasis (Real.sqrt_pos_of_pos hν) (layeredCirclePotential V hV) (layeredCirclePotential a ha)
    (layeredCirclePotential_symmetric V hV) (layeredCirclePotential_symmetric a ha)
    (hApos z₀) (hApos z₁) (fun u => (layeredCirclePotential_inner_bounds a ha hlo' hhi' u).1)
    (fun u => (layeredCirclePotential_inner_bounds a ha hlo' hhi' u).2)
    (fun q => layeredMeanSlope J F*q) (measurable_const.mul measurable_id) hmodel

/-- The layered transverse material gives an all-energy exclusion
threshold uniform in the closed slope of every fixed smooth axial profile. -/
theorem closedSlopeField_allEnergy_noFlat_of_smooth_layered
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (B J F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun t : ℝ => J (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) (hApos : ∀ z, 0 < layeredPerpendicularConductivity B J F z) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor (layeredTransverseMatrix B J F) R) c ψ) E :=
  closedSlopeField_allEnergy_noFlat_of_smooth_of_thinBand α hα hαpos
    (layeredTransverseMatrix B J F)
    (layeredTransverseMatrix_continuous B J F (continuous_of_smooth_circle hB)
      (continuous_of_smooth_circle hJ) (continuous_of_smooth_circle hF))
    (layeredTransverseMatrix_symmetric B J F) (layeredTransverseMatrix_positive B J F hFpos hApos)
    (layeredTransverseMatrix_uniformThinBand_and_centralGap B J F hB hJ hF hFpos hApos).1

/-- The literal axial-dependent laboratory shear of a smooth layered
matrix has no flat bands at sufficiently large transverse strength. -/
theorem laboratoryShearField_allEnergy_noFlat_of_smooth_layered
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (ψ : UnitAddCircle → ℝ) (hψ : ContDiff ℝ ∞ (fun t : ℝ => ψ (t : UnitAddCircle)))
    (B J F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun t : ℝ => J (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) (hApos : ∀ z, 0 < layeredPerpendicularConductivity B J F z) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ E : ℝ,
      ¬ Flat (laboratoryShearField α ψ (fun z => !![B z,J z; J z,F z]) R) E := by
  let G (z : UnitAddCircle) : Matrix (Fin 2) (Fin 2) ℝ := !![B z,J z; J z,F z]
  have hG (i j : Fin 2) : Continuous fun z => G z i j := by
    fin_cases i <;> fin_cases j
    · exact continuous_of_smooth_circle hB
    · exact continuous_of_smooth_circle hJ
    · exact continuous_of_smooth_circle hJ
    · exact continuous_of_smooth_circle hF
  have hGsym (z : UnitAddCircle) (i j : Fin 2) : G z i j = G z j i :=
    layeredTransverseMatrix_symmetric B J F (fun _ => z) i j
  have hGpos (z : UnitAddCircle) (u : Fin 2 → ℝ) (hu : u ≠ 0) : 0 < ∑ i, ∑ j, G z i j*(u i*u j) :=
    layeredTransverseMatrix_positive B J F hFpos hApos (fun _ => z) u hu
  exact laboratoryShearField_allEnergy_noFlat α hα hαpos ψ hψ G hG hGsym hGpos
    (layeredTransverseMatrix_uniformThinBand_and_centralGap B J F hB hJ hF hFpos hApos).1

/-- A single transverse constant gives the quartic sufficient stiffness
at every derivative cutoff satisfying the signed exterior budget. -/
theorem closedSlopeField_allEnergy_noFlat_of_quartic_stiffness_layered
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a A₀ A₄ : ℝ} (ha : 0 < a) (hfloor : ∀ x : Cell, a ≤ α x)
    (hA₀ : 0 ≤ A₀) (hA₄ : 0 ≤ A₄) (h₀ : ∀ x : Cell, |α x| ≤ A₀)
    (h₄ : ∀ x : Cell, ‖((scalarMomentum 0)^[4] (fun y => (α y : ℂ))) x‖ ≤ A₄)
    (B J F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun t : ℝ => J (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) (hApos : ∀ z, 0 < layeredPerpendicularConductivity B J F z) :
    ∃ γ > 0, ∀ N : ℕ, (let e := axialDerivativeEnvelope A₀ A₄
      axialSameSignError N e + (∑' j, axialOuterCrossEnvelope N e j) ≤ a) →
      ∀ R > (strongTransverseQuadraticConstant α hα a/γ)*((N : ℝ)+1)^4,
        ∀ (c : TransversePhase) (ψ : Cell → ℝ), TransverseFunction ψ →
          ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
            ¬ Flat (closedSlopeField α (scaleTransverseTensor (layeredTransverseMatrix B J F) R) c ψ) E := by
  obtain ⟨γ,hγ,hGap⟩ := (layeredTransverseMatrix_uniformThinBand_and_centralGap
    B J F hB hJ hF hFpos hApos).2
  refine ⟨γ,hγ,fun N hN => ?_⟩
  exact closedSlopeField_allEnergy_of_smooth_quartic_stiffness α hα ha hfloor hA₀ hA₄ h₀ h₄
    (layeredTransverseMatrix B J F)
    (layeredTransverseMatrix_continuous B J F (continuous_of_smooth_circle hB)
      (continuous_of_smooth_circle hJ) (continuous_of_smooth_circle hF))
    (layeredTransverseMatrix_symmetric B J F) (layeredTransverseMatrix_positive B J F hFpos hApos)
    N hN hγ (fun c E => let ⟨b,_,h⟩ := hGap N c E; ⟨b,h⟩)

private theorem smoothScalar_of_finiteRealFourier {f : Cell → ℝ} (hf : FiniteRealFourier f) :
    SmoothPeriodicScalar (fun x => (f x : ℂ)) := by
  obtain ⟨L,hL⟩ := hf
  have hL' (x : Cell) : (f x : ℂ) = (L.map (fun a => a.2*mFourier a.1 x)).sum := hL x
  have hchar (n : Index) : ContDiff ℝ ∞ (fun y : Phase => mFourier n (torusProjection y)) := by
    simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
    apply contDiff_prod
    intro j _
    exact Complex.contDiff_exp.comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j))).div_const _)
  unfold SmoothPeriodicScalar
  have he : ((fun x => (f x : ℂ)) ∘ torusProjection) =
      fun y : Phase => (L.map (fun a => a.2*mFourier a.1 (torusProjection y))).sum :=
    funext fun y => hL' (torusProjection y)
  rw [he]
  clear hL hL' he
  induction L with
  | nil => exact contDiff_const
  | cons a L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (contDiff_const.mul (hchar a.1)).add ih

private theorem smooth_circle_of_finiteRealFourier_lift (i : Fin 3) {f : UnitAddCircle → ℝ}
    (h : FiniteRealFourier (fun x : Cell => f (x i))) :
    ContDiff ℝ ∞ (fun t : ℝ => f (t : UnitAddCircle)) := by
  have hcurve : ContDiff ℝ ∞ (fun t : ℝ => Pi.single i t : ℝ → Phase) := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j
      convert (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)) using 1
      funext t
      simp only [Pi.single_eq_same,id_eq]
    · simpa only [Pi.single_eq_of_ne hj] using (contDiff_const :
        ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)))
  have h₁ := (smoothScalar_of_finiteRealFourier h).comp hcurve
  have h₂ := Complex.reCLM.contDiff.comp h₁
  convert h₂ using 1
  funext t
  simp only [Function.comp_apply,torusProjection,Pi.single_eq_same,Complex.reCLM_apply,Complex.ofReal_re]

/-- The finite Fourier laboratory example has literal finite Fourier
entries and all-energy exclusion once the transverse strength is large. -/
theorem laboratoryShearField_finiteRealFourier_and_noFlat_of_layered
    (α : Cell → ℝ) (hα : FiniteRealFourier α) (hαpos : ∀ x, 0 < α x)
    (ψ : UnitAddCircle → ℝ) (hψ : FiniteRealFourier (fun x : Cell => ψ (x 0)))
    (B J F : UnitAddCircle → ℝ)
    (hB : FiniteRealFourier (fun x : Cell => B (x 2)))
    (hJ : FiniteRealFourier (fun x : Cell => J (x 2)))
    (hF : FiniteRealFourier (fun x : Cell => F (x 2)))
    (hFpos : ∀ z, 0 < F z) (hApos : ∀ z, 0 < layeredPerpendicularConductivity B J F z) :
    ∃ R₀ > 0, ∀ R > R₀,
      (∀ i j, FiniteRealFourier (fun x =>
        laboratoryShearField α ψ (fun z => !![B z,J z; J z,F z]) R x i j)) ∧
      ∀ E : ℝ, ¬ Flat (laboratoryShearField α ψ (fun z => !![B z,J z; J z,F z]) R) E := by
  have hψs := smooth_circle_of_finiteRealFourier_lift 0 hψ
  obtain ⟨R₀,hR₀,hno⟩ := laboratoryShearField_allEnergy_noFlat_of_smooth_layered α
    (smoothScalar_of_finiteRealFourier hα) hαpos ψ hψs B J F
    (smooth_circle_of_finiteRealFourier_lift 2 hB) (smooth_circle_of_finiteRealFourier_lift 2 hJ)
    (smooth_circle_of_finiteRealFourier_lift 2 hF) hFpos hApos
  refine ⟨R₀,hR₀,fun R hR => ⟨?_,hno R hR⟩⟩
  have hG (i j : Fin 2) :
      FiniteRealFourier (fun x : Cell => (!![B (x 2),J (x 2); J (x 2),F (x 2)] : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
    fin_cases i <;> fin_cases j
    · exact hB
    · exact hJ
    · exact hJ
    · exact hF
  exact laboratoryShearField_finiteRealFourier hα hψ hψs (fun z => !![B z,J z; J z,F z]) hG R

end PeriodicAcoustic.Class37

