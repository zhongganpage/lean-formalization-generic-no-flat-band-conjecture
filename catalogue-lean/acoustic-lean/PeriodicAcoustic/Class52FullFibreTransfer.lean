import PeriodicAcoustic.Class52MeanZeroGraph
import PeriodicAcoustic.Class43CrossingRank
import PeriodicAcoustic.PassiveSolenoidalReduction
import Mathlib.Analysis.Normed.Ring.Units

/-! From the mean-zero comparison at one transverse phase to a nearby
omitted real fibre for the literal Class 49 coefficient. -/

noncomputable section

open Filter Set UnitAddTorus MeasureTheory
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class52

open Class43 Class49
attribute [local instance] circleHaarMeasureSpace
set_option backward.isDefEq.respectTransparency false

local instance : NormedSpace ℂ meanZeroGraph :=
  (Submodule.innerProductSpace meanZeroGraph).toNormedSpace

private theorem passiveMeanMode_zero_iff (n : Index) : PassiveMeanMode {0} n ↔ n 0 = 0 := by
  simp [PassiveMeanMode]

private theorem axialProjection_eq_passiveMean (u : formGraph 0) :
    axialProjection 0 u = passiveMeanGraph {0} 0 u := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub]
  apply sub_eq_zero.mpr
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,axialProjection_value_coeff,passiveMeanGraph_value,
    passiveMeanL2_coeff,passiveMeanMode_zero_iff]

private theorem tensor_passiveSolenoidal : tensor.PassiveSolenoidalData {0} := by
  constructor
  · intro n hn i j hi hj
    have hn0 : n ≠ 0 := by
      intro h
      exact hn ((passiveMeanMode_zero_iff n).mpr (by simp [h]))
    have hi0 : i ≠ 0 := by simpa only [Finset.mem_singleton] using hi
    simp [TrigTensor.coefficient,tensor,hn0,hi0]
  · intro n j hj
    have hj0 : j ≠ 0 := by simpa only [Finset.mem_singleton] using hj
    by_cases hn : n = 0 <;> simp [TrigTensor.coefficient,tensor,hn,hj0]

private theorem formPencil_axialProjection_commute (k : Phase) (hk : k 0 = 0)
    (E : ℝ) (u : formGraph 0) :
    formPencil tensor.field tensor.boundedField E k (axialProjection 0 u) =
      axialProjection 0 (formPencil tensor.field tensor.boundedField E k u) := by
  simp only [axialProjection_eq_passiveMean]
  apply tensor.formPencil_passiveMean_reduce tensor_passiveSolenoidal _ E u
  intro j hj
  obtain rfl := Finset.mem_singleton.mp hj
  exact hk

private theorem formPencil_eq_zero_of_weak (k : Phase) (E : ℝ) (u : formGraph 0)
    (h : ∀ v : FormVector k, weakForm tensor.field v (fibreChart k u) =
      (E : ℂ)*inner ℂ v.val (fibreChart k u).val) :
    formPencil tensor.field tensor.boundedField E k u = 0 := by
  apply ext_inner_left ℂ
  intro v
  rw [inner_formPencil_physical,← chart_apply,← chart_apply,h,chart_value,chart_value,
    sub_self,inner_zero_right]

private theorem weak_of_formPencil_eq_zero (k : Phase) (E : ℝ) (u : formGraph 0)
    (h : formPencil tensor.field tensor.boundedField E k u = 0) :
    ∀ v : FormVector k, weakForm tensor.field v (fibreChart k u) =
      (E : ℂ)*inner ℂ v.val (fibreChart k u).val := by
  intro v
  have hv := congrArg (inner ℂ ((fibreChart k).symm v)) h
  rw [inner_formPencil_physical,← chart_apply,← chart_apply,
    (fibreChart k).apply_symm_apply,inner_zero_right] at hv
  apply sub_eq_zero.mp
  simpa only [← chart_value k u,← chart_value k ((fibreChart k).symm v),
    (fibreChart k).apply_symm_apply] using hv

private theorem compression_apply_coe_of_mem (T : formGraph 0 →L[ℂ] formGraph 0)
    (u : meanZeroGraph) (hu : T u.1 ∈ meanZeroGraph) :
    (meanZeroCompression T u : formGraph 0) = T u.1 :=
  congrArg Subtype.val (meanZeroGraph.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,hu⟩)

/-- Mean-zero absence for the stationary real fibre is invertibility of
the exact bounded compression on the same closed form graph. -/
theorem meanZeroCompression_isUnit_of_absent (k : Phase) (hk : k 0 = 0) (E : ℝ)
    (hAbs : ¬ ∃ f : FormVector k, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = (E : ℂ)*inner ℂ v.val f.val) :
    IsUnit (meanZeroCompression (formPencil tensor.field tensor.boundedField E k)) := by
  let T := formPencil tensor.field tensor.boundedField E k
  let P := axialProjection 0
  have hComm : ∀ u, T (P u) = P (T u) := formPencil_axialProjection_commute k hk E
  have hInv (u : meanZeroGraph) : T u.1 ∈ meanZeroGraph := by
    change P (T u.1) = 0
    rw [← hComm, show P u.1 = 0 from u.property,map_zero]
  have hKill (u : meanZeroGraph) (hu : T u.1 = 0) : u = 0 := by
    by_contra h
    apply hAbs
    refine ⟨fibreChart k u.1, ?_, ?_, weak_of_formPencil_eq_zero k E u.1 hu⟩
    · intro hz
      rw [chart_value] at hz
      exact h (Subtype.ext (formGraph_zero_of_value_zero 0 u.1 hz))
    · rw [chart_value]
      exact (mem_meanZeroGraph_iff u.1).mp u.property
  have hRes (u : formGraph 0) : u-P u ∈ meanZeroGraph := by
    change P (u-P u) = 0
    rw [map_sub,axialProjection_idempotent,sub_self]
  have hKer (u : formGraph 0) (hu : T u = 0) : P u = u := by
    have hu' : T (u-P u) = 0 := by rw [map_sub,hComm,hu,map_zero,sub_zero]
    have h := congrArg Subtype.val (hKill ⟨u-P u,hRes u⟩ hu')
    exact (sub_eq_zero.mp h).symm
  have hSym := Inertia.formPencil_symmetric tensor.field tensor.boundedField
    tensor.field_symmetric E k
  have hClosed := (formPencil_finite_ker_closed_range tensor.field tensor.boundedField
    (1/50) (by norm_num) elliptic E k).2
  have hRange : T.range = T.kerᗮ := by
    have hSA : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hSym
    have h := T.orthogonal_ker
    rw [← ContinuousLinearMap.star_eq_adjoint,hSA.star_eq,
      hClosed.submodule_topologicalClosure_eq] at h
    exact h.symm
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    exact hKill v ((compression_apply_coe_of_mem T v (hInv v)).symm.trans
      (congrArg Subtype.val (show meanZeroCompression T v = 0 from hv)))
  · intro y
    have hy : y.1 ∈ T.range := by
      rw [hRange,Submodule.mem_orthogonal']
      intro v hv
      have hProj : inner ℂ (P y.1) v = inner ℂ y.1 (P v) :=
        axialProjection_inner 0 0 y.1 v
      rw [← hKer v hv,← hProj,show P y.1 = 0 from y.property,inner_zero_left]
    obtain ⟨v,hv⟩ := hy
    refine ⟨⟨v-P v,hRes v⟩,Subtype.ext ?_⟩
    rw [compression_apply_coe_of_mem T _ (hInv _)]
    change T (v-P v) = y.1
    rw [map_sub,hComm,show T v = y.1 from hv,show P y.1 = 0 from y.property,sub_zero]

private def transverseShift (k : Phase) (t : ℝ) : Phase :=
  k+t • (![0,1,0] : Phase)

private theorem transverseShift_axial (k : Phase) (t : ℝ) :
    transverseShift k t 0 = k 0 := by simp [transverseShift]

private theorem freeCoincidences_countable (k : Phase) (E : ℝ) :
    {t : ℝ | ∃ n : Index, modeWeight (transverseShift k t) n = E}.Countable := by
  rw [show {t : ℝ | ∃ n : Index, modeWeight (transverseShift k t) n = E} =
      ⋃ n : Index, {t : ℝ | modeWeight (transverseShift k t) n = E} by ext t; simp]
  apply Set.countable_iUnion
  intro n
  let a := 2*Real.pi*(n 1 : ℝ)+k 1
  let C := (2*Real.pi*(n 0 : ℝ)+k 0)^2+(2*Real.pi*(n 2 : ℝ)+k 2)^2
  have hW (t : ℝ) : modeWeight (transverseShift k t) n = (a+t)^2+C := by
    simp only [modeWeight,momentum,Fin.sum_univ_three,transverseShift,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,show (![0,1,0] : Phase) 0 = 0 from rfl,
      show (![0,1,0] : Phase) 1 = 1 from rfl,show (![0,1,0] : Phase) 2 = 0 from rfl,
      mul_zero,add_zero,mul_one,a,C]
    ring
  let Z := {t : ℝ | modeWeight (transverseShift k t) n = E}
  change Z.Countable
  by_cases hZ : Z.Nonempty
  · obtain ⟨s,hs⟩ := hZ
    refine ((Set.finite_singleton (-2*a-s)).insert s).countable.mono ?_
    intro t ht
    have h1 : modeWeight (transverseShift k s) n = E := hs
    have h2 : modeWeight (transverseShift k t) n = E := ht
    rw [hW] at h1 h2
    have hProd : (t-s)*(t+s+2*a) = 0 := by nlinarith only [h1,h2]
    rcases mul_eq_zero.mp hProd with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp h))
    · have ht' : t = -2*a-s := by linarith only [h]
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr ht'))
  · exact Set.not_nonempty_iff_eq_empty.mp hZ ▸ Set.countable_empty

private theorem axialZeroMode_test (k : Phase) (hk : k 0 = 0) (u : FormVector k)
    (n : Index) (hn : n 0 = 0) :
    weakForm tensor.field (modeVector k n) u =
      (modeWeight k n : ℂ)*inner ℂ (modeVector k n).val u.val := by
  rw [← weakForm_mode_left]
  have hg : (modeVector k n).grad 0 = 0 := by simp [modeVector,momentum,hk,hn]
  apply integral_congr_ae
  have hz : ∀ᵐ x ∂(volume : Measure Cell), ((modeVector k n).grad 0) x = 0 := by
    rw [hg]
    exact Lp.coeFn_zero ..
  filter_upwards [hz] with x hx
  simp [pairing, Fin.sum_univ_three, field_eq, identityField, hx,
    show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]

/-- If the certified mean-zero block omits an energy, some arbitrarily
nearby real transverse phase omits it in the full physical fibre. -/
theorem frequently_not_present_of_meanZero_absent (k : Phase) (hk : k 0 = 0) (E : ℝ)
    (hAbs : ¬ ∃ f : FormVector k, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = (E : ℂ)*inner ℂ v.val f.val) :
    ∃ᶠ t : ℝ in 𝓝 0, ¬ Present tensor.field (transverseShift k t) E := by
  let P (t : ℝ) := formPencil tensor.field tensor.boundedField E (transverseShift k t)
  let T (t : ℝ) := meanZeroCompression (P t)
  have hZero : transverseShift k 0 = k := by simp [transverseShift]
  have hUnit : IsUnit (T 0) := by
    simpa only [T,P,hZero] using meanZeroCompression_isUnit_of_absent k hk E hAbs
  have hP : Continuous P := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hk' : AnalyticAt ℝ (transverseShift k) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact ((analyticAt_formPencil tensor.field tensor.boundedField E (transverseShift k t)).comp hk').continuousAt
  have hT : Continuous T :=
    continuous_const.clm_comp (hP.clm_comp continuous_const)
  let U := T ⁻¹' {L | IsUnit L}
  have hU : IsOpen U :=
    (Units.isOpen (R := meanZeroGraph →L[ℂ] meanZeroGraph)).preimage hT
  have hDense := (freeCoincidences_countable k E).dense_compl ℝ
  rw [frequently_iff]
  intro p hp
  obtain ⟨V,hVp,hV,hV0⟩ := mem_nhds_iff.mp hp
  obtain ⟨t,ht,hAvoid⟩ := dense_iff_inter_open.mp hDense (V ∩ U) (hV.inter hU)
    ⟨0,hV0,hUnit⟩
  refine ⟨t,hVp ht.1,?_⟩
  rintro ⟨u,hu,hw⟩
  have ht0 : transverseShift k t 0 = 0 := (transverseShift_axial k t).trans hk
  have hMean : ZeroAxialMean u.val := by
    intro n hn
    have hTest := hw (modeVector (transverseShift k t) n)
    rw [axialZeroMode_test _ ht0 _ _ hn] at hTest
    change _*inner ℂ (mFourierBasis n) u.val = _*inner ℂ (mFourierBasis n) u.val at hTest
    rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr] at hTest
    by_contra hc
    exact hAvoid ⟨n,Complex.ofReal_injective (mul_right_cancel₀ hc hTest)⟩
  let x := (fibreChart (transverseShift k t)).symm u
  have hx : fibreChart (transverseShift k t) x = u := (fibreChart _).apply_symm_apply u
  have hxVal : formGraphValue 0 x = u.val := by rw [← chart_value (transverseShift k t) x,hx]
  let y : meanZeroGraph := ⟨x,(mem_meanZeroGraph_iff x).mpr (hxVal.symm ▸ hMean)⟩
  have hxP : P t x = 0 := formPencil_eq_zero_of_weak _ E x (by simpa only [hx] using hw)
  have hyT : T t y = 0 := by
    change meanZeroGraph.orthogonalProjectionOnto (P t x) = 0
    rw [hxP,map_zero]
  have hBij := ContinuousLinearMap.isUnit_iff_bijective.mp (show IsUnit (T t) from ht.2)
  have hy : y = 0 := hBij.1 (hyT.trans (map_zero (T t)).symm)
  exact hu (by rw [← hxVal,show x = 0 from congrArg Subtype.val hy,map_zero])

/-- The nearby-phase transfer in the form needed for an interval bracket. -/
theorem exists_not_present_of_meanZero_absent (k : Phase) (hk : k 0 = 0) (E : ℝ)
    (hAbs : ¬ ∃ f : FormVector k, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = (E : ℂ)*inner ℂ v.val f.val) :
    ∃ k' : Phase, ¬ Present tensor.field k' E := by
  obtain ⟨t,ht⟩ := (frequently_not_present_of_meanZero_absent k hk E hAbs).exists
  exact ⟨transverseShift k t,ht⟩

end PeriodicAcoustic.Class52
