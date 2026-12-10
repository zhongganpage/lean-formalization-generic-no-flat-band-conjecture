import PeriodicAcoustic.Class44HighEnergyRankOpticalPullback

/-! An above-barrier energy selects one optical graph equivalence,
uniformly controlling the inverse mass and the scalar correction. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class39 Class41

attribute [local instance] circleHaarMeasureSpace
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem exists_markedRepresentative (x : Cell) :
    ∃ y : Phase, torusProjection y = x ∧ y 0 ∈ Icc (0:ℝ) 1 := by
  let R (i : Fin 3) := AddCircle.equivIoc (1:ℝ) 0 (x i)
  refine ⟨fun i => (R i : ℝ), ?_, ⟨(R 0).2.1.le, by simpa only [zero_add] using (R 0).2.2⟩⟩
  funext i
  exact AddCircle.coe_equivIoc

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

/-- For every above-barrier momentum, one normalized graph equivalence
implements the exact centered form and preserves the passive zero
sector. Its inverse has an energy-independent physical mass bound. -/
theorem exists_layeredEnergy_rankOneGraph_normalized
    (F B : ℝ → ℝ) {Bmax Flo Fhi : ℝ}
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (hFper : Function.Periodic F 1) (hBper : Function.Periodic B 1)
    (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q E : ℝ), 0 < E → q^2*Bmax ≤ E/2 →
      let e := E*opticalLength F (layeredEnergyWeight B (q^2/E))^2
      let V := axialProfile (fun z => q^2*B z)
      ∃ (hV : BoundedPotential V) (W : CellL2 →L[ℂ] CellL2), ‖W‖ ≤ K ∧
        ∀ k : Phase, ∃ N : formGraph k ≃ₗ[ℂ] formGraph k,
          (∀ i : Fin 3, i ≠ 0 → ∀ u : formGraph k,
            formGraphGrad k i (N u) = 0 ↔ formGraphGrad k i u = 0) ∧
          (∀ v, ‖formGraphValue k (N.symm v)‖ ≤ Real.sqrt (2/Flo)*‖formGraphValue k v‖) ∧
          ∀ v u : formGraph k,
            weakForm (rankOneAxialField 1) (formGraphEquiv k (N v)) (formGraphEquiv k (N u)) +
              inner ℂ (formGraphValue k (N v)) (W (formGraphValue k (N u))) -
              (e : ℂ)*inner ℂ (formGraphValue k (N v)) (formGraphValue k (N u)) =
            weakForm (rankOneAxialField (axialProfile F)) (formGraphEquiv k v) (formGraphEquiv k u) +
              inner ℂ (formGraphValue k v) (potentialOperator V hV (formGraphValue k u)) -
              (E : ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  obtain ⟨K,hK,hKbound⟩ := exists_uniform_layeredEnergyDensityCorrection_bound F B hF hB hFlo
    hFbounds hBmaxPos hB0 hBmax
  refine ⟨K,hK,?_⟩
  intro q E hE hq
  dsimp only
  let r := q^2/E
  have hr0 : 0 ≤ r := div_nonneg (sq_nonneg q) hE.le
  have hrmax : r*Bmax ≤ 1/2 := by
    dsimp only [r]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hE).mpr (by linarith only [hq])
  have hr : r ∈ Icc 0 (1/(2*Bmax)) := by
    refine ⟨hr0,(le_div_iff₀ (by positivity : 0 < 2*Bmax)).mpr ?_⟩
    linarith only [hrmax]
  have hFpos z := hFlo.trans_le (hFbounds z).1
  let C := layeredEnergyWeight B r
  have hWeight (z : ℝ) : 0 < C z :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (layeredEnergyWeight_bounds hr0 hB0 hBmax hrmax z).1
  let j := opticalJacobian F C
  let J := axialProfile j
  let chart := layeredEnergyOpticalChart F B r hF hB hFper hBper hFpos hWeight
  let e := E*opticalLength F C^2
  have hjper := opticalJacobian_periodic F C hFper (layeredEnergyWeight_periodic hBper _)
  have hjpos := opticalJacobian_pos F C hF.continuous
    (layeredEnergyWeight_smooth hB _).continuous hFpos hWeight
  have hJs := axialProfile_smooth j hjper
    (opticalJacobian_smooth F C hF (layeredEnergyWeight_smooth hB _) hFpos hWeight)
  let D := chart.displacements J (axialProfile_lift j hjper) hjpos
  let α := axialProfile F
  let V := axialProfile (fun z => q^2*B z)
  let a := axialOpticalTransportedProfile D.ψ J α
  let f := rankOneOpticalDensity D.ψ J α
  let ρ := displacementJacobian D.ψ
  let hρ := continuous_boundedPotential D.smooth_inverse.jacobian_continuous
  have hVper : Function.Periodic (fun z => q^2*B z) 1 := fun z => by
    change q^2*B (z+1) = q^2*B z
    rw [hBper z]
  have hVs := axialProfile_smooth _ hVper (contDiff_const.mul hB)
  have hV := continuous_boundedPotential (torusProjection_quotient.continuous_iff.mpr hVs.continuous)
  have hV' := continuous_boundedPotential
    ((torusProjection_quotient.continuous_iff.mpr hVs.continuous).comp D.smooth_inverse.map_continuous)
  obtain ⟨hf,hfpos,hEq⟩ := rankOneOpticalDensity_properties D α hJs
    (axialProfile_smooth F hFper hF) (axialProfile_positive j hjpos) (axialProfile_positive F hFpos)
  have ha (x : Cell) : 0 < a x :=
    mul_pos (sq_pos_of_pos (axialProfile_positive j hjpos _)) (axialProfile_positive F hFpos _)
  obtain ⟨W₀,hM,hGraph,hSymbol⟩ := rankOneAxial_graphCongruence_weighted_symbol a ρ f
    (V ∘ displacementMap D.ψ) hρ hV' hf hfpos ha hEq E
  let W := W₀+(e : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  have hVlift (y : Phase) : V (displacementMap D.ψ (torusProjection y)) =
      q^2*B (chart.map.symm (y 0)) := by
    unfold V
    rw [← displacementLift_descends,D.inverse_lift,axialProfile_lift _ hVper]
    simp [axialCoordinateLift]
  have halift (y : Phase) : a (torusProjection y) = layeredEnergyOpticalPrincipal F chart (y 0) := by
    unfold a α
    rw [axialOpticalTransportedProfile_lift D (axialProfile_lift j hjper),axialProfile_lift F hFper]
    simp [layeredEnergyOpticalPrincipal,axialCoordinateLift,mul_comm]
  have hflift (y : Phase) : f (torusProjection y) = layeredEnergyDensity F chart (y 0) := by
    unfold f rankOneOpticalDensity J α
    rw [← displacementLift_descends,D.inverse_lift,axialProfile_lift j hjper,axialProfile_lift F hFper]
    simp [layeredEnergyDensity,axialCoordinateLift,mul_comm,j,C]
  have hSym (u : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), ∀ y : Phase, torusProjection y = x →
      W u x = (layeredEnergyDensityCorrection F chart (y 0) : ℂ)*u x := by
    filter_upwards [hSymbol u,Lp.coeFn_add (W₀ u) ((e : ℂ) • u),Lp.coeFn_smul (e : ℂ) u]
      with x hx hadd hsmul
    intro y hy
    subst x
    change W₀ u (torusProjection y) = ((axialDensityCorrection 1 f (torusProjection y) : ℂ) +
      ((V (displacementMap D.ψ (torusProjection y)) : ℂ)-E)/(a (torusProjection y) : ℂ))*
      u (torusProjection y) at hx
    change (W₀ u+(e : ℂ) • u) (torusProjection y) = _
    change (W₀ u+(e : ℂ) • u) (torusProjection y) =
      W₀ u (torusProjection y)+((e : ℂ) • u) (torusProjection y) at hadd
    rw [hadd,hx,hsmul,axialDensityCorrection_unit_lift f _ hflift,hVlift,halift]
    simp only [Pi.smul_apply,smul_eq_mul,← Complex.ofReal_sub,← Complex.ofReal_div]
    rw [layeredEnergyOptical_largeTerm_div F B hE hFpos hWeight hF.continuous hB.continuous chart (y 0)]
    unfold layeredEnergyDensityCorrection
    dsimp only [e,C,r]
    push_cast
    ring
  have hW : ‖W‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hSym u] with x hx
    obtain ⟨y,hy,hy0⟩ := exists_markedRepresentative x
    rw [hx y hy,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hKbound r hr chart _ hy0) (norm_nonneg _)
  refine ⟨hV,W,hW,?_⟩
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
  · intro v
    let c := Real.sqrt (2/Flo)
    have hc : c^2 = 2/Flo := Real.sq_sqrt (by positivity)
    have hcoeff : ∀ᵐ x ∂(volume : Measure Cell), ρ x ≤ c^2*f x^2 := by
      apply Eventually.of_forall
      intro x
      obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
      have hflo : Flo/2 ≤ a (torusProjection y) := by
        rw [halift]
        exact (layeredEnergyOpticalPrincipal_bounds F B hF.continuous hB.continuous hFlo hFbounds
          hr0 hB0 hBmax hrmax chart (y 0)).1
      have hScale : 1 ≤ c^2*a (torusProjection y) := by
        rw [hc,div_mul_eq_mul_div]
        apply (le_div_iff₀ hFlo).mpr
        linarith only [hflo]
      rw [← hEq]
      have hρ₀ : 0 ≤ ρ (torusProjection y) := abs_nonneg _
      calc
        _ = ρ (torusProjection y)*1 := (mul_one _).symm
        _ ≤ ρ (torusProjection y)*(c^2*a (torusProjection y)) := mul_le_mul_of_nonneg_left hScale hρ₀
        _ = _ := by ring
    change ‖formGraphValue k (P.map (G₁.symm v))‖ ≤ c*‖formGraphValue k v‖
    refine (norm_graphPullback_le_densityMultiplier hConductivity P hρ f hf
      (Real.sqrt_nonneg _) hcoeff (G₁.symm v)).trans_eq ?_
    rw [← hG.value]
    change c*‖formGraphValue k (G₁ (G₁.symm v))‖ = _
    rw [G₁.apply_symm_apply]
  · intro v u
    have hOld := hPair V hV hV' E (P.map.symm v) (P.map.symm u)
    simp only [P.map.apply_symm_apply] at hOld
    change weakForm (rankOneAxialField 1) (formGraphEquiv k (G (P.map.symm v)))
        (formGraphEquiv k (G (P.map.symm u))) +
        inner ℂ (formGraphValue k (G (P.map.symm v))) (W (formGraphValue k (G (P.map.symm u)))) -
        (e : ℂ)*inner ℂ (formGraphValue k (G (P.map.symm v))) (formGraphValue k (G (P.map.symm u))) = _
    refine Eq.trans ?_ ((hGform (P.map.symm v) (P.map.symm u)).trans hOld.symm)
    simp only [W,add_apply,smul_apply,one_apply_eq_self,inner_add_right,inner_smul_right]
    ring

end PeriodicAcoustic.Class44
