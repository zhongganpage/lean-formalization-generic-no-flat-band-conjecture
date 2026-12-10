import PeriodicAcoustic.Class201BlockSpectralTest
import PeriodicAcoustic.Class201MixedPanelNonpersistence

/-! Exact spectrum of the physical cosine example, tested by its negative
resolvent on the full mass space. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance : (volume : Measure UnitAddCircle).IsOpenPosMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsOpenPosMeasure

open private class201ActiveIndex class201_activeSubspace_mem class201_activeBasis_mem
  from PeriodicAcoustic.Class201ActiveModeProjection
open private activeProjection passivePotential_nonneg passiveLevel_nonneg from PeriodicAcoustic.Class201NegativeBlocks
open private class201TestProfile class201TestProfile_eq_div class201TestProfile_depends
  class201_test_projection class201_test_preserves_sector class201_normSq_active_projections
  from PeriodicAcoustic.Class201BlockSpectralTest

private theorem finite_active_levels (a b M : ℝ) (hM : 0 ≤ M) :
    {j : Class201ActiveLabel | passivePanelFree a b j.1 j.2 ≤ M}.Finite := by
  obtain ⟨K,hK⟩ := exists_nat_gt (M+1+|a|+|b|)
  have hKfinite := Set.finite_Icc (-(K : ℤ)) (K : ℤ)
  refine (hKfinite.prod hKfinite).subset ?_
  rintro ⟨m,n⟩ h
  change ((m : ℝ)+a)^2 + 2*((n : ℝ)+b)^2 ≤ M at h
  have hm : |(m : ℝ)+a| ≤ M+1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by linarith)).mp
    rw [sq_abs]
    nlinarith only [h,sq_nonneg ((n : ℝ)+b),sq_nonneg M,hM]
  have hn : |(n : ℝ)+b| ≤ M+1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by linarith)).mp
    rw [sq_abs]
    nlinarith only [h,sq_nonneg ((m : ℝ)+a),sq_nonneg M,hM]
  have hma : |(m : ℝ)| ≤ (K : ℝ) := by
    calc
      |(m : ℝ)| = |((m : ℝ)+a)-a| := by rw [add_sub_cancel_right]
      _ ≤ |(m : ℝ)+a|+|a| := abs_sub _ _
      _ ≤ (K : ℝ) := by linarith only [hm,hK,abs_nonneg b]
  have hnb : |(n : ℝ)| ≤ (K : ℝ) := by
    calc
      |(n : ℝ)| = |((n : ℝ)+b)-b| := by rw [add_sub_cancel_right]
      _ ≤ |(n : ℝ)+b|+|b| := abs_sub _ _
      _ ≤ (K : ℝ) := by linarith only [hn,hK,abs_nonneg a]
  exact ⟨⟨by exact_mod_cast (abs_le.mp hma).1, by exact_mod_cast (abs_le.mp hma).2⟩,
    ⟨by exact_mod_cast (abs_le.mp hnb).1, by exact_mod_cast (abs_le.mp hnb).2⟩⟩

private theorem testProfiles_bounded_below (c a b β μ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (hout : μ ∉ class201LiteralModeEnergies c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j x, δ ≤ |class201TestProfile c a b β μ hc hβ j x| := by
  let p := class201TestProfile c a b β μ hc hβ
  let M := 2*|μ+β|+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnonzero (j : Class201ActiveLabel) (x : Cell) : p j x ≠ 0 := by
    rw [class201TestProfile_eq_div]
    apply div_ne_zero
    · intro he
      exact hout ⟨j.1,j.2,x,(sub_eq_zero.mp he).symm⟩
    · exact (add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (passiveLevel_nonneg a b j) hβ)
        (passivePotential_nonneg c hc x)).ne'
  have hlocal (j : Class201ActiveLabel) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ |p j x| := by
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := Cell))
      (p j).continuous.abs.continuousOn
    exact ⟨_,abs_pos.mpr (hnonzero j x),fun y => hx (Set.mem_univ y)⟩
  have hfinite (s : Set Class201ActiveLabel) (hs : s.Finite) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ s, ∀ x, δ ≤ |p j x| := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert j s hj _ ih =>
      obtain ⟨d,hd,hds⟩ := ih
      obtain ⟨e,he,hej⟩ := hlocal j
      refine ⟨min d e,lt_min hd he,?_⟩
      intro i hi x
      rcases Set.mem_insert_iff.mp hi with rfl | hi
      · exact (min_le_right _ _).trans (hej x)
      · exact (min_le_left _ _).trans (hds i hi x)
  obtain ⟨d,hd,hds⟩ := hfinite _ (finite_active_levels a b M hM)
  refine ⟨min d (1/2),lt_min hd (by norm_num),?_⟩
  intro j x
  by_cases hj : passivePanelFree a b j.1 j.2 ≤ M
  · exact (min_le_left _ _).trans (hds j hj x)
  · refine (min_le_right _ _).trans ?_
    let D := passivePanelFree a b j.1 j.2+β+class201PassivePotential c x
    have hD : 0 < D := add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (passiveLevel_nonneg a b j) hβ) (passivePotential_nonneg c hc x)
    have hbig : 2*|μ+β| ≤ D := by
      dsimp only [M] at hj
      dsimp only [D]
      linarith only [lt_of_not_ge hj,hβ,passivePotential_nonneg c hc x]
    have hdiv : |(μ+β)/D| ≤ 1/2 := by
      rw [abs_div,abs_of_pos hD,div_le_iff₀ hD]
      linarith only [hbig]
    change 1/2 ≤ |1-(μ+β)*D⁻¹|
    rw [← div_eq_mul_inv]
    exact (by linarith only [(abs_le.mp hdiv).2] : (1:ℝ)/2 ≤ 1-(μ+β)/D).trans (le_abs_self _)

private theorem test_isUnit_of_outside (c a b β μ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β)
    (hout : μ ∉ class201LiteralModeEnergies c a b) :
    IsUnit (1 - ((μ+β : ℝ) : ℂ) • R.physical) := by
  let T : CellL2 →L[ℂ] CellL2 := 1 - ((μ+β : ℝ) : ℂ) • R.physical
  let p := class201TestProfile c a b β μ hc hβ
  obtain ⟨δ,hδ,hp⟩ := testProfiles_bounded_below c a b β μ hc hβ hout
  have hsector (f : CellL2) (j : Class201ActiveLabel) :
      δ*‖activeProjection j f‖ ≤ ‖activeProjection j (T f)‖ := by
    rw [← le_inv_mul_iff₀ hδ]
    rw [class201_test_projection c a b β μ hc hβ R j f]
    change ‖activeProjection j f‖ ≤ δ⁻¹ *
      ‖potentialOperator (p j) (continuous_boundedPotential (p j).continuous) (activeProjection j f)‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [potentialOperator_ae (p j) (continuous_boundedPotential (p j).continuous)
      (activeProjection j f)] with x hx
    rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [le_inv_mul_iff₀ hδ]
    exact mul_le_mul_of_nonneg_right (hp j x) (norm_nonneg _)
  have hT : LinearMap.IsSymmetric T.toLinearMap := by
    have hR := (class201_negativeResolvent_isSelfAdjoint c a b β hc hβ R).isSymmetric
    have hId : (LinearMap.id : CellL2 →ₗ[ℂ] CellL2).IsSymmetric := fun _ _ => rfl
    exact hId.sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal (μ+β)) hR)
  have hPositive : ComplexCoercive (T^2) (δ^2) := by
    intro f
    have hs := (class201_normSq_active_projections f).mul_left (δ^2)
    have ht := class201_normSq_active_projections (T f)
    have hsle : δ^2*‖f‖^2 ≤ ‖T f‖^2 := by
      rw [← hs.tsum_eq,← ht.tsum_eq]
      apply hs.summable.tsum_le_tsum (fun j => ?_) ht.summable
      rw [← mul_pow]
      exact (sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg _)) (norm_nonneg _)).mpr (hsector f j)
    change δ^2*‖f‖^2 ≤ (inner ℂ f ((T^2) f)).re
    have hTT : inner ℂ (T f) (T f) = inner ℂ f (T (T f)) := hT f (T f)
    rw [show (T^2) f = T (T f) by rw [pow_two]; rfl,← hTT]
    change δ^2*‖f‖^2 ≤ RCLike.re (inner ℂ (T f) (T f))
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact hsle
  apply (isUnit_pow_iff (n := 2) (by decide)).mp
  exact ⟨(hPositive.equiv (sq_pos_of_pos hδ)).toUnit,rfl⟩

private theorem test_not_isUnit_of_inside (c a b β μ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β)
    (hin : μ ∈ class201LiteralModeEnergies c a b) :
    ¬ IsUnit (1 - ((μ+β : ℝ) : ℂ) • R.physical) := by
  obtain ⟨m,n,x₀,hx₀⟩ := hin
  let j : Class201ActiveLabel := (m,n)
  let i := class201ActiveIndex j
  let T : CellL2 →L[ℂ] CellL2 := 1 - ((μ+β : ℝ) : ℂ) • R.physical
  let p := class201TestProfile c a b β μ hc hβ j
  intro hT
  obtain ⟨δ,hδ,hbound⟩ := eventually_operator_lower_bound (F := fun _ : ℝ => T) (E := 0)
    continuousAt_const hT
  have hLow (f : CellL2) : δ*‖f‖ ≤ ‖T f‖ := mem_of_mem_nhds hbound f
  let S := {x : Cell | |p x| < δ/2}
  have hS : IsOpen S := isOpen_lt p.continuous.abs continuous_const
  have hpx₀ : p x₀ = 0 := by
    change class201TestProfile c a b β μ hc hβ j x₀ = 0
    rw [class201TestProfile_eq_div,hx₀,sub_self,zero_div]
  have hS₀ : x₀ ∈ S := by simpa only [S,Set.mem_ofPred_eq,hpx₀,abs_zero] using half_pos hδ
  have hSpos := hS.measure_pos (μ := (volume : Measure Cell)) ⟨x₀,hS₀⟩
  let I : Cell → ℝ := S.indicator (fun _ => 1)
  have hI : BoundedPotential I := by
    refine ⟨(measurable_const.indicator hS.measurableSet).aestronglyMeasurable,⟨1,?_⟩⟩
    exact Eventually.of_forall fun x => by by_cases hx : x ∈ S <;> simp [I,hx]
  have hIp : ∃ p₀ : UnitAddCircle → ℝ, ∀ x, I x = p₀ (x 2) := by
    obtain ⟨p₀,hp₀⟩ := class201TestProfile_depends c a b β μ hc hβ j
    refine ⟨fun y => if |p₀ y| < δ/2 then 1 else 0,fun x => ?_⟩
    change S.indicator (fun _ => (1 : ℝ)) x = _
    rw [Set.indicator_apply]
    change (if |p x| < δ/2 then 1 else 0) = _
    rw [hp₀ x]
  let v : CellL2 := mFourierBasis i
  let u : CellL2 := potentialOperator I hI v
  have hv : activeProjection j v = v := by
    apply (class201_activeSubspace_mem j v).mp
    have hv' := class201_activeBasis_mem i
    have hi : (i 0,i 1) = j := rfl
    rwa [hi] at hv'
  have hu : activeProjection j u = u := by
    change activeProjection j (potentialOperator I hI v) = potentialOperator I hI v
    rw [class201_passive_scalar_commutes hI hIp,hv]
  let w : CellL2 := indicatorConstLp 2 hS.measurableSet (measure_ne_top volume S) (1 : ℂ)
  have hwpos : 0 < ‖w‖ := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    have hvol := ENNReal.toReal_pos hSpos.ne' (measure_ne_top volume S)
    simp only [norm_one,one_mul]
    exact Real.rpow_pos_of_pos hvol _
  have hu_a : ∀ᵐ x : Cell ∂volume, u x = (I x : ℂ) * mFourier i x := by
    filter_upwards [potentialOperator_ae I hI v,coeFn_mFourierLp 2 i] with x hU hV
    change _ = (I x : ℂ) * _ at hU
    rw [hU]
    change _ * mFourierBasis i x = _
    rw [coe_mFourierBasis,hV]
  have huPos : 0 < ‖u‖ := by
    apply hwpos.trans_le
    have he : ‖w‖ ≤ 1*‖u‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hu_a,indicatorConstLp_coeFn (p := 2) (hs := hS.measurableSet)
        (hμs := measure_ne_top volume S) (c := (1 : ℂ))] with x hx hw
      rw [hx,hw,norm_mul,one_mul]
      have hnorm : ‖mFourier i x‖ = 1 := by
        simp only [mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,Circle.norm_coe,Finset.prod_const_one]
      rw [hnorm,mul_one]
      by_cases ht : x ∈ S <;> simp [I,ht]
    simpa only [one_mul] using he
  have hTu := class201_test_preserves_sector c a b β μ hc hβ R j hu
  change T u = potentialOperator p (continuous_boundedPotential p.continuous) u at hTu
  have hSmall : ‖T u‖ ≤ (δ/2)*‖u‖ := by
    rw [hTu]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [potentialOperator_ae p (continuous_boundedPotential p.continuous) u,hu_a] with x hx hux
    rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases ht : x ∈ S
    · exact mul_le_mul_of_nonneg_right (show |p x| ≤ δ/2 from ht.le) (norm_nonneg _)
    · have hz : u x = 0 := by rw [hux]; simp [I,ht]
      rw [hz,norm_zero,mul_zero,mul_zero]
  have := (hLow u).trans hSmall
  have hHalf : δ/2 < δ := by linarith only [hδ]
  exact (mul_lt_mul_of_pos_right hHalf huPos).not_ge this

/-- The physical spectrum of an increment represented through its bounded
negative-shift resolvent. The test also applies at the shift itself. -/
def class201PhysicalIncrementSpectrum (c a b β : ℝ)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β) : Set ℝ :=
  {μ | ¬ IsUnit (1 - ((μ+β : ℝ) : ℂ) • R.physical)}

/-- The physical spectrum is the entire union of the two-label intervals
with an exact copy of the literal passive cosine range in each component. -/
theorem class201PhysicalIncrementSpectrum_eq (c a b β : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β) :
    class201PhysicalIncrementSpectrum c a b β R = passivePanelSpectrum c a b := by
  rw [← class201LiteralModeEnergies_eq hc]
  ext μ
  change (¬ IsUnit (1 - ((μ+β : ℝ) : ℂ) • R.physical)) ↔ μ ∈ class201LiteralModeEnergies c a b
  exact ⟨fun h => by_contra fun hout => h (test_isUnit_of_outside c a b β μ hc hβ R hout),
    test_not_isUnit_of_inside c a b β μ hc hβ R⟩

/-- The four concrete reference phases satisfy the separation premise used
by the principal-plus-potential comparison and counting theorems. -/
theorem class201_separated_four_panel_exists (c : ℝ) (hc₀ : 1/2 < c) (hc₁ : c < 3/4) :
    ∃ β > 0, ∃ R : ∀ j : Fin 4, IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c)
      (class201ActivePhase (if j.val % 2 = 1 then 1/2 else 0) (if 2 ≤ j.val then 1/2 else 0)) β,
      MixedIncrementPanelSeparates R := by
  let a (j : Fin 4) : ℝ := if j.val % 2 = 1 then 1/2 else 0
  let b (j : Fin 4) : ℝ := if 2 ≤ j.val then 1/2 else 0
  have hc : 0 < c := by linarith only [hc₀]
  obtain ⟨β,hβ,⟨R⟩⟩ := class201_exists_commonNegativeGraphResolvent c a b
  refine ⟨β,hβ,R,?_⟩
  intro μ _
  by_contra! h
  have hempty : (⋂ j : Fin 4, class201PhysicalIncrementSpectrum c (a j) (b j) β (R j)) = ∅ := by
    simp_rw [class201PhysicalIncrementSpectrum_eq _ _ _ _ hc hβ,← class201LiteralModeEnergies_eq hc]
    exact (class201LiteralModeEnergies_panel hc₀ hc₁).1
  have hall : μ ∈ ⋂ j : Fin 4, class201PhysicalIncrementSpectrum c (a j) (b j) β (R j) :=
    Set.mem_iInter.mpr h
  rw [hempty] at hall
  exact hall

/-- Every two real active phases intersect for the same concrete profile. -/
theorem class201_physical_pair_intersects (c : ℝ) (hc₀ : 1/2 < c) (hc₁ : c < 3/4)
    (a a' b b' β : ℝ) (hβ : 0 < β)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β)
    (R' : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a' b') β) :
    (class201PhysicalIncrementSpectrum c a b β R ∩ class201PhysicalIncrementSpectrum c a' b' β R').Nonempty := by
  have hc : 0 < c := by linarith only [hc₀]
  rw [class201PhysicalIncrementSpectrum_eq c a b β hc hβ,
    class201PhysicalIncrementSpectrum_eq c a' b' β hc hβ,← class201LiteralModeEnergies_eq hc,
    ← class201LiteralModeEnergies_eq hc]
  exact (class201LiteralModeEnergies_panel hc₀ hc₁).2 a a' b b'

end PeriodicAcoustic
