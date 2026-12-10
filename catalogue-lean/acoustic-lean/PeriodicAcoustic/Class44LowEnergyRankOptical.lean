import PeriodicAcoustic.Class41LowEnergyOptical
import PeriodicAcoustic.Class44HighEnergyRankOpticalPullback

/-! The fixed low-energy optical chart acts on all vectors of the
form graph and preserves every trial-space dimension. -/

noncomputable section

open Filter Function MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class39 Class41

attribute [local instance] circleHaarMeasureSpace

private theorem scalarMomentum_passive_of_axialLift (f : Cell → ℝ) (g : ℝ → ℝ)
    (hLift : ∀ y : Phase, f (torusProjection y) = g (y 0)) (i : Fin 3) (hi : i ≠ 0) :
    scalarMomentum i (fun x => (f x : ℂ)) = 0 := by
  funext x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  have hLine : (fun t : ℝ => (f (torusProjection y+coordinateShift i t) : ℂ)) =
      fun _ => (g (y 0) : ℂ) := by
    funext t
    rw [← torusProjection_translate,hLift]
    simp [coordinateUnit,Ne.symm hi]
  simp only [scalarMomentum,coordinateDeriv,hLine,deriv_const,mul_zero,Pi.zero_apply]

/-- The fixed optical chart conjugates the entire one-coordinate weak
form and its mass. The mass factor is independent of the momentum. -/
theorem exists_layeredLow_rankOneGraph_normalized
    (F B : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (hFper : Function.Periodic F 1) (hBper : Function.Periodic B 1)
    (hFpos : ∀ z, 0 < F z) (q : ℝ)
    (hV : BoundedPotential (axialProfile (fun z => q^2*B z))) :
    let V := axialProfile (fun z => q^2*B z)
    let S := layeredLowOpticalScale F
    let W := layeredLowCircleCorrection F hF hFper hFpos
    let B' := layeredLowCircleB F B hF hFper hFpos
    let Q := fun x : Cell => W (x 0)+q^2*B' (x 0)
    ∃ hQ : BoundedPotential Q, ∀ k : Phase, ∃ N : formGraph k ≃ₗ[ℂ] formGraph k,
      (∀ i : Fin 3, i ≠ 0 → ∀ u : formGraph k,
        formGraphGrad k i (N u) = 0 ↔ formGraphGrad k i u = 0) ∧
      (∀ u : formGraph k, ‖formGraphValue k (N u)‖^2 = (1/S)*‖formGraphValue k u‖^2) ∧
      ∀ v u : formGraph k,
        weakForm (rankOneAxialField 1) (formGraphEquiv k (N v)) (formGraphEquiv k (N u)) +
          inner ℂ (formGraphValue k (N v)) (potentialOperator Q hQ (formGraphValue k (N u))) =
        weakForm (rankOneAxialField (axialProfile F)) (formGraphEquiv k v) (formGraphEquiv k u) +
          inner ℂ (formGraphValue k v) (potentialOperator V hV (formGraphValue k u)) := by
  let c : ℝ → ℝ := fun _ => 1
  let j := opticalJacobian F c
  let J := axialProfile j
  let chart := layeredLowOpticalChart F hF hFper hFpos
  let S := layeredLowOpticalScale F
  let D := fixedAxialOpticalDisplacement F hF hFper hFpos
  let α := axialProfile F
  let V := axialProfile (fun z => q^2*B z)
  let a := axialOpticalTransportedProfile D.ψ J α
  let f := rankOneOpticalDensity D.ψ J α
  let Wr := layeredEnergyDensityCorrection F chart
  let Br := layeredLowTransportedB F B chart
  let Q := fun x : Cell => circleProfile Wr (x 0) + q^2*circleProfile Br (x 0)
  have hS : 0 < S := layeredLowOpticalScale_pos F hF.continuous hFpos
  have hjper : Periodic j 1 := opticalJacobian_periodic F c hFper (fun _ => rfl)
  have hjpos := opticalJacobian_pos F c hF.continuous continuous_const hFpos (fun _=>zero_lt_one)
  have hjs := opticalJacobian_smooth F c hF contDiff_const hFpos (fun _=>zero_lt_one)
  have hB'per : Periodic (fun z => q^2*B z) 1 := fun z => by
    change q^2*B (z+1) = q^2*B z
    rw [hBper z]
  have hVs := axialProfile_smooth _ hB'per (contDiff_const.mul hB)
  have hV' := continuous_boundedPotential
    ((torusProjection_quotient.continuous_iff.mpr hVs.continuous).comp D.smooth_inverse.map_continuous)
  have hWrper : Periodic Wr 1 := layeredEnergyDensityCorrection_periodic F chart hFper hjper
  have hBrper : Periodic Br 1 := layeredLowTransportedB_periodic F B chart hBper
  have hWrs : ContDiff ℝ ∞ Wr := layeredEnergyDensityCorrection_smooth F chart hF hjs hFpos hjpos
  have hBrs : ContDiff ℝ ∞ Br := layeredLowTransportedB_smooth F B chart hB
  have hQ : BoundedPotential Q := continuous_boundedPotential
    (((circleProfile_continuous Wr hWrper hWrs).comp (continuous_apply 0)).add
      (continuous_const.mul ((circleProfile_continuous Br hBrper hBrs).comp (continuous_apply 0))))
  obtain ⟨hf,hfpos,hEq⟩ := rankOneOpticalDensity_properties D α (axialProfile_smooth j hjper hjs)
    (axialProfile_smooth F hFper hF) (axialProfile_positive j hjpos) (axialProfile_positive F hFpos)
  have ha : a = fun _ => (1/S : ℝ) :=
    axialOpticalTransportedProfile_reference F hFper hFpos D.ψ
  let ρ := displacementJacobian D.ψ
  let hρ := continuous_boundedPotential D.smooth_inverse.jacobian_continuous
  obtain ⟨W,hM,hGraph,hSymbol⟩ := rankOneAxial_graphCongruence_weighted_symbol a ρ f
    (V ∘ displacementMap D.ψ) hρ hV' hf hfpos
    (fun _ => by rw [ha]; exact one_div_pos.mpr hS) hEq 0
  have hVlift (y : Phase) : V (displacementMap D.ψ (torusProjection y)) =
      q^2*B (chart.map.symm (y 0)) := by
    unfold V
    rw [← displacementLift_descends,D.inverse_lift,axialProfile_lift _ hB'per]
    rfl
  have hflift (y : Phase) : f (torusProjection y) = layeredEnergyDensity F chart (y 0) := by
    unfold f rankOneOpticalDensity J α
    rw [← displacementLift_descends,D.inverse_lift,axialProfile_lift j hjper,axialProfile_lift F hFper]
    exact congrArg Real.sqrt (mul_comm _ _)
  have hW : W = potentialOperator Q hQ := by
    ext u : 1
    apply Lp.ext
    filter_upwards [hSymbol u,potentialOperator_ae Q hQ u] with x hx hQae
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    change W u (torusProjection y) =
      ((axialDensityCorrection 1 f (torusProjection y) : ℂ)
        + ((V (displacementMap D.ψ (torusProjection y)) : ℂ)-0)/(a (torusProjection y) : ℂ))*
        u (torusProjection y) at hx
    rw [hQae,hx,axialDensityCorrection_unit_lift f _ hflift,hVlift,ha]
    change _ = ((circleProfile Wr (↑(y 0)) + q^2*circleProfile Br (↑(y 0)) : ℝ) : ℂ)*_
    rw [circleProfile_lift Wr hWrper,circleProfile_lift Br hBrper]
    simp only [sub_zero,layeredLowTransportedB,Wr,Br,layeredEnergyDensityCorrection,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one]
    field_simp [show (S : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hS.ne',
      show (layeredEnergyDensity F chart (y 0) : ℂ) ≠ 0 from
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (hFpos _) (hjpos _))).ne')]
    dsimp only [S]
    ring
  refine ⟨hQ,?_⟩
  intro k
  obtain ⟨P,hConductivity,hPassive,hPair⟩ := axialOptical_rankOne_graphPullback D α k
  obtain ⟨G,hG,hGbij,hGform⟩ := hGraph k
  let G₁ := LinearEquiv.ofBijective G.toLinearMap hGbij
  let N := P.map.symm.toLinearEquiv.trans G₁
  refine ⟨N,?_,?_,?_⟩
  · intro i hi u
    have hDi : smoothL2Mul (scalarMomentum i (fun x => (f x : ℂ))) (smooth_scalarMomentum hf i) = 0 := by
      ext1 v
      apply Lp.ext
      filter_upwards [continuousScalarL2Mul_ae ⟨_,(smooth_scalarMomentum hf i).continuous⟩ v,
        Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Cell))] with x hx hzero
      change smoothL2Mul (scalarMomentum i (fun x => (f x : ℂ))) (smooth_scalarMomentum hf i) v x = _ at hx
      rw [hx]
      change scalarMomentum i (fun x => (f x : ℂ)) x * v x = _
      rw [scalarMomentum_passive_of_axialLift f _ hflift i hi,Pi.zero_apply,zero_mul,zero_apply]
      simpa only [Pi.zero_apply] using hzero.symm
    change formGraphGrad k i (G (P.map.symm u)) = 0 ↔ _
    rw [graphMultiplier_passiveGrad_eq_zero_iff k _ _ G hG hM i hDi]
    simpa only [P.map.apply_symm_apply] using (hPassive i hi (P.map.symm u)).symm
  · intro u
    let u' := P.map.symm u
    let v := formGraphValue k u'
    let y := formGraphValue k (G u')
    have hy : ∀ᵐ x ∂(volume : Measure Cell), y x = (f x : ℂ)*v x := by
      change ∀ᵐ x ∂(volume : Measure Cell), formGraphValue k (G u') x = _
      rw [hG.value]
      exact continuousScalarL2Mul_ae ⟨_,hf.continuous⟩ v
    have hY : ‖y‖^2 = ∫ x, ‖y x‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner y y)]
      exact integral_congr_ae (Eventually.of_forall fun x =>
        (norm_sq_eq_re_inner (𝕜 := ℂ) (y x)).symm)
    have hMass : ‖formGraphValue k (P.map u')‖^2 = ∫ x, ρ x*‖v x‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),hConductivity.mass_pullback P hρ u' u']
      exact (potentialOperator_re_eq_weighted_integral ρ hρ v).2
    have hu' : P.map u' = u := P.map.apply_symm_apply u
    change ‖y‖^2 = (1/S)*‖formGraphValue k u‖^2
    rw [← hu', hMass, hY, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hy] with x hx
    have hScale : ρ x*a x = f x^2 := hEq x
    rw [ha] at hScale
    rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← hScale]
    ring
  · intro v u
    have hOld := hPair V hV hV' 0 (P.map.symm v) (P.map.symm u)
    simp only [P.map.apply_symm_apply,Complex.ofReal_zero,zero_mul,zero_smul,sub_zero] at hOld
    have hNew := hGform (P.map.symm v) (P.map.symm u)
    rw [hW] at hNew
    simp only [Complex.ofReal_zero,zero_smul,sub_zero] at hNew
    exact hNew.trans hOld.symm

end PeriodicAcoustic.Class44
