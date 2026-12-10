import PeriodicAcoustic.Class58WindowData
import PeriodicAcoustic.Class57UniformOperatorNeighborhood

/-! The connected Class 58 window persists throughout one open uniform
operator-norm ball, conditional on its physical endpoint certificates. -/

noncomputable section

open Set UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class58

open Class49 Class57

/-- A common real phase panel works throughout the entire extended
physical window, uniformly in the original coefficient's neighborhood. -/
theorem exists_uniformOpNorm_ball_of_endpointInertia
    (h55 : NoFlatOn tensor.field (Icc 0 (((2070:ℝ)/100)*Real.pi^2)))
    (h58 : ∀ i : Fin 6, EndpointInertia (windowRow i)) :
    ∃ (r : ℝ) (P : Finset Phase), 0 < r ∧
      tensor.field ∈ coefficientUniformOpBall tensor.field r ∧
      @IsOpen Field coefficientUniformEMetricSpace.toUniformSpace.toTopologicalSpace
        (coefficientUniformOpBall tensor.field r) ∧
      ∀ (B : Field) (_ : BoundedField B) (_ : ∀ x i j, B x i j = B x j i),
        B ∈ coefficientUniformOpBall tensor.field r →
        RealElliptic B ((1-eta B)/50) ∧ 0 < (1-eta B)/50 ∧
        ∀ E ∈ Icc 0 (((2614:ℝ)/100)*Real.pi^2), ∃ k ∈ P, ¬ Present B k E := by
  let M : ℝ := ((2614:ℝ)/100)*Real.pi^2
  have hbase : NoFlatOn tensor.field (Icc 0 M) := noFlatOn_Class58_of_endpointInertia h55 h58
  obtain ⟨P,g,hg,_,hnear⟩ := exists_same_panel_of_operatorNorm_perturbation
    tensor.field tensor.boundedField tensor.field_symmetric (1/50) (by norm_num) elliptic M hbase
  have hM : 0 < M := by dsimp [M]; positivity
  let r := (1/50 : ℝ)*(g/(M+g))
  have hr : 0 < r := by dsimp [r]; positivity
  have hcen : tensor.field ∈ coefficientUniformOpBall tensor.field r := by
    change coefficientUniformEDist tensor.field tensor.field < ENNReal.ofReal r
    rw [show coefficientUniformEDist tensor.field tensor.field = 0 from
      coefficientUniformEMetricSpace.edist_self _]
    exact ENNReal.ofReal_pos.mpr hr
  have hOpen : @IsOpen Field coefficientUniformEMetricSpace.toUniformSpace.toTopologicalSpace
      (coefficientUniformOpBall tensor.field r) :=
    @Metric.isOpen_eball Field tensor.field coefficientUniformEMetricSpace.toPseudoEMetricSpace
      (ENNReal.ofReal r)
  refine ⟨r,P,hr,hcen,hOpen,fun B hB hsym hball => ?_⟩
  have hd : coefficientUniformEDist tensor.field B < ENNReal.ofReal r := by
    rw [show coefficientUniformEDist tensor.field B = coefficientUniformEDist B tensor.field from
      coefficientUniformEMetricSpace.edist_comm _ _]
    exact hball
  have hfinite := ne_top_of_lt hd
  rw [coefficientUniformEDist_eq_ofReal _ _ hfinite,ENNReal.ofReal_lt_ofReal_iff hr] at hd
  have hη : eta B < g/(M+g) := by
    unfold eta
    dsimp only [r] at hd
    linarith only [hd]
  have hsmall : eta B < 1 := hη.trans
    ((div_lt_one (add_pos hM hg)).mpr (by linarith only [hM]))
  exact ⟨elliptic_of_eta_lt_one B hfinite hsmall,by positivity,
    hnear B hB hsym (coefficientUniformOpNorm tensor.field B)
      (coefficientUniformOpNorm_nonneg tensor.field B) hd
      (coefficientDifferenceOpNorm_le_uniformOpNorm tensor.field B hfinite)⟩

end PeriodicAcoustic.Class58
