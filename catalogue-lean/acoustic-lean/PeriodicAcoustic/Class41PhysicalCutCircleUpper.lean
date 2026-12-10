import PeriodicAcoustic.Class41CircleIntegralForm
import PeriodicAcoustic.Class41CirclePartitionEnergy
import PeriodicAcoustic.Class41CutCircleLocalObserve

/-! A nodal cut of an actual shifted-circle upper trial embeds into
the finite sum of its local periodic Fourier observation spaces. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus Module
open scoped BigOperators ENNReal Interval InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class37

attribute [local instance] circleHaarMeasureSpace
local instance cutUpperOnePositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1000000 in
/-- Any finite closed upper trial, cut at the mesh nodes, embeds into
the local low Fourier coefficient spaces for the lower cell potentials. -/
theorem shiftedCircle_exists_upper_cut_observe
    {β κ E : ℝ} (hκ : 0 < κ) (V : UnitAddCircle → ℝ) (hV : Continuous V)
    {J : ℕ} (hJ : 0 < J) (vmin : Fin J → ℝ)
    (hvmin : ∀ (j : Fin J) (t : ℝ),
      t ∈ Icc ((j.val : ℝ)/(J : ℝ)) (((j.val : ℝ)+1)/(J : ℝ)) → vmin j ≤ V (t : UnitAddCircle))
    (U : Submodule ℂ (ShiftedCircleGraph β)) [FiniteDimensional ℂ U]
    (hU : ∀ u ∈ U, u ≠ 0 → shiftedCircleQuadratic κ 0 V 0 hV continuous_const u ≤ E*shiftedCircleMass u) :
    ∃ cut : Submodule ℂ U, finrank ℂ U ≤ finrank ℂ cut + J ∧
      ∃ observe : cut →ₗ[ℂ] CutCircleCoefficientSpace
        ((1 / (J : ℝ)) / (2 * Real.pi * Real.sqrt κ)) (fun j => E-vmin j),
        Injective observe := by
  classical
  have hJr : 0 < (J:ℝ) := by exact_mod_cast hJ
  let T := 1 / (J : ℝ)
  let hT : Fact (0 < T) := ⟨div_pos zero_lt_one hJr⟩
  let x (j : ℕ) := (j : ℝ) / (J : ℝ)
  have hx₀ : x 0 = 0 := by simp [x]
  have hxJ : x J = 1 := div_self hJr.ne'
  have hxend : x J = x 0 + 1 := by rw [hx₀, zero_add]; exact hxJ
  have hxstep (j : ℕ) : x j + T = x (j+1) := by
    simp only [x, T, Nat.cast_add, Nat.cast_one, add_div]
  have hxmono : Monotone x := fun i j h => div_le_div_of_nonneg_right (by exact_mod_cast h) hJr.le
  have hxI (j : ℕ) (hj : j < J) : 0 ≤ x j ∧ x (j+1) ≤ 1 := by
    refine ⟨?_,?_⟩
    · simpa only [hx₀] using hxmono (Nat.zero_le j)
    · simpa only [hxJ] using hxmono (Nat.succ_le_of_lt hj)
  have hxlt (j : ℕ) : x j < x (j+1) := by rw [← hxstep]; exact lt_add_of_pos_right _ hT.out
  let nodes := (Finset.range J).image (fun j => (x j : UnitAddCircle))
  have hNodeCount : nodes.card ≤ J := Finset.card_image_le.trans_eq (Finset.card_range J)
  let Fv : U →ₗ[ℂ] CircleFourierL2 := (shiftedCircleValue β).comp U.subtype
  have hGrad (u : U) : Summable (fun n : ℤ =>
      ‖((2 * Real.pi * (n : ℝ) + β : ℝ) : ℂ) * fourierCoeff (Fv u) n‖^2) := by
    change Summable (fun n : ℤ => ‖((2 * Real.pi * (n : ℝ) + β : ℝ) : ℂ) *
      fourierCoeff (shiftedCircleValue β (u : ShiftedCircleGraph β)) n‖^2)
    simpa only [← shiftedCircleMomentum_coeff (u : ShiftedCircleGraph β)] using
      (hasSum_sq_fourierCoeff (shiftedCircleMomentum β (u : ShiftedCircleGraph β))).summable
  have hNodal := @exists_circleFourier_nodeTrace_of_shiftedMomentum U
    inferInstance inferInstance (inferInstance : FiniteDimensional ℂ U) β Fv hGrad nodes
  rcases hNodal with ⟨G, hG, cut, hCut, hDim⟩
  let scale := T/(2*Real.pi*Real.sqrt κ)
  let Observe : cut →ₗ[ℂ] CutCircleCoefficientSpace scale (fun j => E-vmin j) :=
    LinearMap.pi fun j => LinearMap.pi fun n =>
      (cutCircleObserve (x j) T β n).toLinearMap.comp (Fv.comp cut.subtype)
  refine ⟨cut, by omega, Observe, ?_⟩
  change Function.Injective Observe
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro w hw
  by_contra hw₀
  have hwNZ : w ≠ 0 := fun h => hw₀ (h.symm ▸ Submodule.zero_mem _)
  let u : ShiftedCircleGraph β := ((w : U) : ShiftedCircleGraph β)
  have huNZ : u ≠ 0 := fun h => hwNZ (Subtype.ext (Subtype.ext h))
  have huU : u ∈ U := (w : U).property
  let f := shiftedCircleValue β u
  let g := shiftedCircleMomentum β u
  let F := G (w : U)
  have hF : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F = f := hG (w : U)
  have hTrace (j : ℕ) (hj : j < J) : F (x j : UnitAddCircle) = 0 :=
    (hCut (w : U)).mp w.property _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  have hTraceLast (j : Fin J) : F ((x j + T : ℝ) : UnitAddCircle) = 0 := by
    rw [hxstep]
    by_cases h : j.val+1 < J
    · exact hTrace _ h
    · have hj : j.val+1 = J := by omega
      rw [hj, hxJ, AddCircle.coe_period, ← AddCircle.coe_zero, ← hx₀]
      exact hTrace 0 hJ
  let cellMass (j : ℕ) := ∫ t in x j..x (j+1), ‖f (t : UnitAddCircle)‖^2
  let cellEnergy (j : ℕ) :=
    ∫ t in x j..x (j+1), κ*‖g (t : UnitAddCircle)‖^2 + V (t : UnitAddCircle)*‖f (t : UnitAddCircle)‖^2
  have hMassSplit : (∑ j : Fin J, cellMass j) = shiftedCircleMass u := by
    have hh := circleFourier_partition_energy f g 0 (fun _ => 1) measurable_const
      (B := 1) (fun _ => by simp) x J hxend (fun j _ => (hxlt j).le) hxI
    simp only [zero_mul, one_mul, zero_add] at hh
    rw [Fin.sum_univ_eq_sum_range, shiftedCircleMass, circleFourierLp_norm_sq_eq_integral]
    exact hh
  let VC : C(UnitAddCircle,ℝ) := ⟨V,hV⟩
  have hEnergySplit : (∑ j : Fin J, cellEnergy j) = shiftedCircleQuadratic κ 0 V 0 hV continuous_const u := by
    rw [shiftedCircleQuadratic_eq_kinetic_add_integral, Fin.sum_univ_eq_sum_range]
    simp only [zero_mul, add_zero]
    exact circleFourier_partition_energy f g κ V hV.measurable (fun z => VC.norm_coe_le_norm z)
      x J hxend (fun j _ => (hxlt j).le) hxI
  have hMassNonneg (j : Fin J) : 0 ≤ cellMass j :=
    intervalIntegral.integral_nonneg (hxlt j).le (fun _ _ => sq_nonneg _)
  have hCell (j : Fin J) : E*cellMass j ≤ cellEnergy j ∧ (0 < cellMass j → E*cellMass j < cellEnergy j) := by
    have ha := (hxI j j.isLt).1
    have hc := (hxI j j.isLt).2
    have hEnd : x j+T ≤ 1 := (hxstep j).trans_le hc
    have hObs (n : ℤ) (hn : n ∈ cutCircleModes scale (E-vmin j)) : cutCircleObserve (x j) T β n f = 0 :=
      congrFun (congrFun (LinearMap.mem_ker.mp hw) j) ⟨n,hn⟩
    have hKin := cutCircle_energy_floor_of_observe_eq_zero hκ (x j) β (E-vmin j) ha hEnd
      f g F hF (shiftedCircleMomentum_coeff u) (hTrace j j.isLt) (hTraceLast j) hObs
    dsimp only at hKin
    rw [hxstep j] at hKin
    let K (t : ℝ) := κ*‖g (t : UnitAddCircle)‖^2
    let P (t : ℝ) := V (t : UnitAddCircle)*‖f (t : UnitAddCircle)‖^2
    have hFI := (circleFourier_restrict_memLp f ha hc).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
    have hGI := (circleFourier_restrict_memLp g ha hc).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
    have hKI : IntervalIntegrable K volume (x j) (x (j.val+1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hxlt j).le).mpr (hGI.const_mul κ)
    have hPI : IntervalIntegrable P volume (x j) (x (j.val+1)) := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hxlt j).le).mpr
      have hCont := hV.comp (AddCircle.continuous_mk' (1:ℝ))
      exact hFI.bdd_mul hCont.aestronglyMeasurable
        (Eventually.of_forall fun t => VC.norm_coe_le_norm (t : UnitAddCircle))
    have hCellSplit : cellEnergy j =
        κ*(∫ t in x j..x (j.val+1), ‖g (t : UnitAddCircle)‖^2) +
          ∫ t in x j..x (j.val+1), P t := by
      change (∫ t in x j..x (j.val+1), K t + P t) = _
      rw [intervalIntegral.integral_add hKI hPI, show (∫ t in x j..x (j.val+1), K t) =
        κ*(∫ t in x j..x (j.val+1), ‖g (t : UnitAddCircle)‖^2) from intervalIntegral.integral_const_mul _ _]
    have hPot : vmin j*cellMass j ≤ ∫ t in x j..x (j.val+1), P t := by
      rw [show cellMass j = ∫ t in x j..x (j.val+1), ‖f (t : UnitAddCircle)‖^2 from rfl,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (hxlt j).le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hxlt j).le).mpr (hFI.const_mul _)) hPI
      intro t ht
      exact mul_le_mul_of_nonneg_right (hvmin j t (by simpa only [x, Nat.cast_add, Nat.cast_one] using ht))
        (sq_nonneg _)
    rw [hCellSplit]
    exact ⟨by linarith only [hKin.1,hPot], fun hp => by linarith only [hKin.2 hp,hPot]⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin J, 0 < cellMass j := by
    by_contra! hn
    have hz (j : Fin J) := le_antisymm (hn j) (hMassNonneg j)
    have hpos := shiftedCircleMass_pos huNZ
    rw [← hMassSplit] at hpos
    simp only [hz, Finset.sum_const_zero, lt_irrefl] at hpos
  have hStrict : (∑ j : Fin J, E*cellMass j) < ∑ j : Fin J, cellEnergy j :=
    Finset.sum_lt_sum (fun i _ => (hCell i).1) ⟨j,Finset.mem_univ j,(hCell j).2 hj⟩
  rw [← Finset.mul_sum, hMassSplit, hEnergySplit] at hStrict
  exact hStrict.not_ge (hU u huU huNZ)


end PeriodicAcoustic.Class41

