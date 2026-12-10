import PeriodicAcoustic.Class577FlatCoordinates

/-! The ordinary-mass flattening in Class 577 gives constant-density weak
plane waves and excludes a flat energy for the full transported spectrum. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class577

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem mode_modulus (n : Index) (x : Cell) : ‖mFourier n x‖ = 1 := by
  simp [mFourier, norm_prod]

private theorem phase_modulus {z : ℂ} (hz : conj z * z = 1) : ‖z‖ = 1 := by
  have h := congrArg norm hz
  simp only [norm_mul, Complex.norm_conj, norm_one] at h
  nlinarith [norm_nonneg z]

private def displacementGauge (k : Phase) (δ : Fin 3 → Cell → ℝ)
    (hδ : SmoothDisplacement δ) : C(Cell, ℂ) :=
  ⟨displacementPhase k δ, Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (hδ.complex_coord i).continuous).mul continuous_const)⟩

private theorem modePullback_ae (k : Phase) (δ : Fin 3 → Cell → ℝ)
    (T : CellL2 →L[ℂ] CellL2)
    (hF : Measure.QuasiMeasurePreserving (displacementMap δ) (volume : Measure Cell) volume)
    (hT : ∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), T g x =
      displacementPhase k δ x * g (displacementMap δ x)) (n : Index) :
    ∀ᵐ x ∂(volume : Measure Cell), T (mFourierBasis n) x =
      displacementPhase k δ x * mFourier n (displacementMap δ x) := by
  have he : (fun x => mFourierBasis (d := Fin 3) n x) =ᵐ[volume] mFourier n := by
    rw [coe_mFourierBasis]
    exact coeFn_mFourierLp 2 n
  filter_upwards [hT (mFourierBasis n), hF.ae_eq_comp he] with x hx h
  exact hx.trans (congrArg (fun z => displacementPhase k δ x * z) h)

private theorem displacement_inverse_phase (k : Phase) {δ η : Fin 3 → Cell → ℝ}
    (h : Function.LeftInverse (displacementLift η) (displacementLift δ)) :
    Function.LeftInverse (displacementMap η) (displacementMap δ) ∧
    ∀ x, displacementPhase k δ x * displacementPhase k η (displacementMap δ x) = 1 := by
  constructor
  · intro x
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends, ← displacementLift_descends, h]
  · intro x
    have hi (i : Fin 3) : η i (displacementMap δ x) = -δ i x := by
      obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
      rw [← displacementLift_descends]
      have he := congrFun (h y) i
      change y i + δ i (torusProjection y) + η i (torusProjection (displacementLift δ y)) = y i at he
      linarith
    simp only [displacementPhase, ← Complex.exp_add, hi, Complex.ofReal_neg, mul_neg, neg_mul,
      Finset.sum_neg_distrib, add_neg_cancel, Complex.exp_zero]

/-- Construct the unit-Jacobian chart while retaining its exact phase
representative. This fixes the gauge consistently across all real phases. -/
theorem smooth_unitJacobian_chartWithPhase (δ η : Fin 3 → Cell → ℝ)
    (hδ : SmoothDisplacement δ) (hη : SmoothDisplacement η)
    (hl : Function.LeftInverse (displacementLift η) (displacementLift δ))
    (hr : Function.RightInverse (displacementLift η) (displacementLift δ))
    (hJac : ∀ x, displacementJacobian δ x = 1) (k : Phase) :
    ∃ P : FibreCoordinatePullback (displacementMap δ) (displacementMatrix δ) k k,
      P.phase = displacementPhase k δ := by
  obtain ⟨hF',hδphase⟩ := displacement_inverse_phase k hl
  obtain ⟨hG',hηphase⟩ := displacement_inverse_phase k hr
  have hJac' (y : Cell) : displacementJacobian η y = 1 := by
    let x := displacementMap η y
    have hb : displacementMap δ x = y := hG' y
    simpa only [hJac,one_mul,hb] using inverse_displacement_jacobian hδ hη hl x
  have bounded {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ)
      (hbij : Function.Bijective (displacementLift χ))
      (hJ : ∀ x, displacementJacobian χ x = 1) : BoundedChartMap (displacementMap χ) :=
    BoundedChartMap.of_integral_substitution _ hχ.map_continuous.measurable _
      (hχ.jacobian_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      1 one_pos (Filter.Eventually.of_forall fun x => (hJ x).ge) (hχ.integral_substitution hbij)
  let hF := bounded hδ ⟨hl.injective,hr.surjective⟩ hJac
  let hG := bounded hη ⟨hr.injective,hl.surjective⟩ hJac'
  obtain ⟨T,hT,hI⟩ := exists_phasePullbackEquiv hF hG hF' hG'
    (displacementGauge k δ hδ) (displacementGauge k η hη) hδphase hηphase
  let D := displacementMatrix δ
  let R := displacementMatrix η
  let hD : BoundedField D := continuous_boundedField hδ.matrix_continuous
  let hR : BoundedField R := continuous_boundedField hη.matrix_continuous
  let J := chartJacobianFactor D hD T.toContinuousLinearMap
  have hTF (g : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), T g x =
      displacementPhase k δ x * g (displacementMap δ x) := hT g
  have hIG (g : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), T.symm g x =
      displacementPhase k η x * g (displacementMap η x) := hI g
  obtain ⟨G,hv,hg⟩ := exists_graphEquiv_of_character_chains k k T J
    (chartJacobianFactor R hR T.symm.toContinuousLinearMap)
    (chainOnCharacters_of_displacement k δ hδ.complex_coord D hD hδ.matrix_complex _
      (modePullback_ae k δ _ hF.quasiMeasurePreserving hTF))
    (chainOnCharacters_of_displacement k η hη.complex_coord R hR hη.matrix_complex _
      (modePullback_ae k η _ hG.quasiMeasurePreserving hIG))
  refine ⟨⟨G, displacementPhase k δ, Filter.Eventually.of_forall (displacementPhase_unit k δ),
    fun u => ?_, fun u p => ?_⟩, rfl⟩
  · rw [hv]
    exact hTF _
  · let g (i : Fin 3) := formGraphGrad k i u
    have he (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Cell), J p i (g i) x =
        (D x i p : ℂ) * (displacementPhase k δ x * g i (displacementMap δ x)) := by
      filter_upwards [fieldEntryCLM_ae D hD i p (T (g i)), hTF (g i)] with x h1 h2
      exact h1.trans (by rw [h2])
    rw [hg]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => J p i (g i)),ae_all_iff.mpr he]
      with x hx hh
    change (∑ i, J p i (g i)) x = displacementPhase k δ x *
      ∑ i, (D x i p : ℂ) * g i (displacementMap δ x)
    rw [hx]
    simp only [Finset.sum_apply,hh,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem modeGraph_value_ae (k : Phase) (n : Index) :
    (fun x => formGraphValue k (phaseGraphMode k n) x) =ᵐ[volume] mFourier n := by
  change (fun x => (mFourierBasis (d := Fin 3) n) x) =ᵐ[volume] mFourier n
  rw [coe_mFourierBasis]
  exact coeFn_mFourierLp 2 n

private theorem constantMode_weak (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (k : Phase) (n : Index) :
    ∀ v : FormVector k, weakForm (constantTensor B hB).field v (modeVector k n) =
      (constantModeEnergy B k n : ℂ) * inner ℂ v.val (modeVector k n).val := by
  apply weak_equation_of_mode_tests (constantTensor B hB).boundedField _ _
  intro m
  rw [constantTensor_mode_test]
  by_cases hm : m = n
  · simp [hm]
  · have hz := (orthonormal_iff_ite.mp mFourierBasis.orthonormal m n)
    change _ * inner ℂ (mFourierBasis m) (mFourierBasis n) =
      _ * inner ℂ (mFourierBasis m) (mFourierBasis n)
    rw [hz, ite_eq_right hm, mul_zero, mul_zero]

private theorem chart_mass {F : Cell → Cell} {D A C : Field}
    (h : ConductivityChange F D A C (fun _ => 1) (fun _ => 1))
    {k : Phase} (P : FibreCoordinatePullback F D k k) (v u : formGraph k) :
    inner ℂ (formGraphValue k (P.map v)) (formGraphValue k (P.map u)) =
      inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  rw [L2.inner_def,L2.inner_def,h.integrate (fun y => inner ℂ (formGraphValue k v y) (formGraphValue k u y))]
  apply integral_congr_ae
  filter_upwards [P.value_ae v,P.value_ae u,P.phase_unit] with x hv hu hz
  simp only [hv,hu,RCLike.inner_apply,Complex.ofReal_one,one_mul,map_mul]
  rw [show P.phase x * formGraphValue k u (F x) * (conj (P.phase x) * conj (formGraphValue k v (F x))) =
      (conj (P.phase x) * P.phase x) * (formGraphValue k u (F x) * conj (formGraphValue k v (F x))) by ring]
  rw [hz,one_mul]

/-- The transported plane wave is nonzero and of modulus one. The additional
quasi-measure-preserving hypothesis follows from the unit-Jacobian chart. -/
theorem chart_unit_modulus_mode {F : Cell → Cell} {D A : Field}
    (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (h : ConductivityChange F D A (constantTensor B hB).field (fun _ => 1) (fun _ => 1))
    (hF : Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume)
    {k : Phase} (P : FibreCoordinatePullback F D k k) (n : Index) :
    ∃ u : FormVector k, ‖u.val‖ = 1 ∧ (∀ᵐ x ∂(volume : Measure Cell), ‖u.val x‖ = 1) ∧
      (∀ v, weakForm A v u = (constantModeEnergy B k n : ℂ) * inner ℂ v.val u.val) ∧
      (fun x => u.val x) =ᵐ[volume] (fun x => P.phase x * mFourier n (F x)) := by
  let w := phaseGraphMode k n
  let u := formGraphEquiv k (P.map w)
  have hu : ‖u.val‖ = 1 := by
    have hw : ‖formGraphValue k w‖ = 1 :=
      (mFourierBasis (d := Fin 3)).orthonormal.norm_eq_one n
    have hm := congrArg Complex.re (chart_mass h P w w)
    change RCLike.re (inner ℂ u.val u.val) = RCLike.re
      (inner ℂ (formGraphValue k w) (formGraphValue k w)) at hm
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ), hw] at hm
    change ‖u.val‖ ^ 2 = 1 ^ 2 at hm
    nlinarith [norm_nonneg u.val]
  have hvalue : (fun x => u.val x) =ᵐ[volume] (fun x => P.phase x * mFourier n (F x)) := by
    filter_upwards [P.value_ae w, hF.ae_eq_comp (modeGraph_value_ae k n)] with x hx hw
    change formGraphValue k w (F x) = mFourier n (F x) at hw
    change formGraphValue k (P.map w) x = _
    rw [hx,hw]
  refine ⟨u,hu,?_,?_,hvalue⟩
  · change ∀ᵐ x ∂(volume : Measure Cell), ‖formGraphValue k (P.map w) x‖ = 1
    filter_upwards [hvalue,P.phase_unit] with x hx hp
    change u.val x = _ at hx
    change ‖u.val x‖ = 1
    rw [hx,norm_mul,phase_modulus hp,one_mul,mode_modulus]
  · intro v
    obtain ⟨v', rfl⟩ := ((formGraphEquiv k).surjective.comp P.map.surjective) v
    change weakForm A (formGraphEquiv k (P.map v')) (formGraphEquiv k (P.map w)) =
      _ * inner ℂ (formGraphValue k (P.map v')) (formGraphValue k (P.map w))
    rw [h.weakForm_pullback, chart_mass h P]
    exact constantMode_weak B hB k n (formGraphEquiv k v')

/-- Each free mode gives a continuous family of physical weak Bloch waves
over all real phases, with constant unit spatial density. -/
theorem smooth_unitJacobian_unit_modulus_family (δ η : Fin 3 → Cell → ℝ)
    (hδ : SmoothDisplacement δ) (hη : SmoothDisplacement η)
    (hl : Function.LeftInverse (displacementLift η) (displacementLift δ))
    (hr : Function.RightInverse (displacementLift η) (displacementLift δ))
    (hJac : ∀ x, displacementJacobian δ x = 1)
    (A : Field) (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (htransform : ∀ x i j, B i j = ∑ p, ∑ r,
      displacementMatrix δ x i p * A x p r * displacementMatrix δ x j r)
    (n : Index) :
    ∃ u : (k : Phase) → FormVector k, Continuous (fun k => (u k).val) ∧
      ∀ k, ‖(u k).val‖ = 1 ∧ (∀ᵐ x ∂(volume : Measure Cell), ‖(u k).val x‖ = 1) ∧
        (∀ v, weakForm A v (u k) = (constantModeEnergy B k n : ℂ) * inner ℂ v.val (u k).val) := by
  have hChart : ConductivityChange (displacementMap δ) (displacementMatrix δ) A
      (constantTensor B hB).field (fun _ => 1) (fun _ => 1) := by
    refine ⟨fun g => ?_,Filter.Eventually.of_forall (fun _ => one_mul _),Filter.Eventually.of_forall ?_⟩
    · simpa only [hJac] using hδ.integral_substitution ⟨hl.injective,hr.surjective⟩ g
    · intro x i j
      simpa only [one_mul,constantTensor_field] using htransform x i j
  have hF := hChart.boundedChartMap hδ.map_continuous.measurable (integrable_const 1)
    1 one_pos (Filter.Eventually.of_forall fun _ => le_rfl)
  have hu (k : Phase) : ∃ u : FormVector k, ‖u.val‖ = 1 ∧
      (∀ᵐ x ∂(volume : Measure Cell), ‖u.val x‖ = 1) ∧
      (∀ v, weakForm A v u = (constantModeEnergy B k n : ℂ) * inner ℂ v.val u.val) ∧
      (fun x => u.val x) =ᵐ[volume] (fun x => displacementPhase k δ x * mFourier n (displacementMap δ x)) := by
    obtain ⟨P,hP⟩ := smooth_unitJacobian_chartWithPhase δ η hδ hη hl hr hJac k
    simpa only [hP] using chart_unit_modulus_mode B hB hChart hF.quasiMeasurePreserving P n
  choose u hnon hdensity hweak hrep using hu
  refine ⟨u,?_,fun k => ⟨hnon k,hdensity k,hweak k⟩⟩
  let f : C(Phase × Cell, ℂ) := ⟨fun p => displacementPhase p.1 δ p.2 * mFourier n (displacementMap δ p.2), by
    apply Continuous.mul
    · unfold displacementPhase
      exact Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
        ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).mul
          ((hδ.complex_coord i).continuous.comp continuous_snd)).mul continuous_const)
    · exact (mFourier n).continuous.comp (hδ.map_continuous.comp continuous_snd)⟩
  let L : C(Cell, ℂ) →L[ℂ] CellL2 := ContinuousMap.toLp 2 volume ℂ
  have hlp (k : Phase) : (u k).val = L (f.curry k) := by
    apply Lp.ext
    exact (hrep k).trans (ContinuousMap.coeFn_toLp _ (f.curry k)).symm
  simp_rw [hlp]
  exact L.continuous.comp f.curry.2

/-- The smooth unit-Jacobian chart makes the entire original coefficient
flat-band-free. The omitting phase is the same as for the constant tensor. -/
theorem smooth_unitJacobian_noFlatOn_univ (δ η : Fin 3 → Cell → ℝ)
    (hδ : SmoothDisplacement δ) (hη : SmoothDisplacement η)
    (hl : Function.LeftInverse (displacementLift η) (displacementLift δ))
    (hr : Function.RightInverse (displacementLift η) (displacementLift δ))
    (hJac : ∀ x, displacementJacobian δ x = 1)
    (A : Field) (hA : BoundedField A) (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (htransform : ∀ x i j, B i j = ∑ p, ∑ r,
      displacementMatrix δ x i p * A x p r * displacementMatrix δ x j r) :
    NoFlatOn A Set.univ := by
  intro E hE
  obtain ⟨k,hk⟩ := constantTensor_noFlatOn_univ B hB a ha hell E hE
  refine ⟨k,fun h => hk ((constantTensor_present_iff B hB k E).mpr ?_)⟩
  exact (smooth_unitJacobian_flattened_spectrum δ η hδ hη hl hr hJac A hA B hB a ha hell
    htransform k E).1.mp h

end PeriodicAcoustic.Class577
