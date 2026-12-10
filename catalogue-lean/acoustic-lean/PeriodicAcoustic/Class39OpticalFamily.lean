import PeriodicAcoustic.Class39OpticalCoefficientConvergence
import PeriodicAcoustic.Class39OpticalPotentialBounds

/-! A complete preparation theorem for a fixed axial optical reference:
profiles, scalar terms, uniform derivative bounds and modal convergence. -/

noncomputable section

set_option maxHeartbeats 1900000

open Function Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem family_axis_derivative_smooth {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 u x : ℂ)) :=
  coordinateDeriv_ofReal u hu 0 ▸ hu.coordinateDerivative 0

private theorem family_axis_derivativeAt {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (x : Cell) :
    HasDerivAt (fun t : ℝ => u (x+coordinateShift 0 t)) (realCoordinateDeriv 0 u x) 0 := by
  have h := hu.hasDerivAt_translate x 0 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal u hu 0] at h
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem family_axis_iterate_sub {u v : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ))) (n : ℕ) :
    (realCoordinateDeriv 0)^[n] (u-v) =
      (realCoordinateDeriv 0)^[n] u-(realCoordinateDeriv 0)^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
      have he : realCoordinateDeriv 0 (u-v) = realCoordinateDeriv 0 u-realCoordinateDeriv 0 v := by
        funext x
        exact ((family_axis_derivativeAt hu x).sub (family_axis_derivativeAt hv x)).deriv
      rw [Function.iterate_succ_apply,he,ih (family_axis_derivative_smooth hu) (family_axis_derivative_smooth hv),
        Function.iterate_succ_apply,Function.iterate_succ_apply]

private theorem family_axis_iterate_smooth {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (n : ℕ) :
    SmoothPeriodicScalar (fun x => ((realCoordinateDeriv 0)^[n] u x : ℂ)) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact family_axis_derivative_smooth ih

theorem exists_axialDerivativesBounded_of_smooth {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (N : ℕ) :
    ∃ B ≥ 0, AxialDerivativesBounded N B u := by
  have hb (n : ℕ) : ∃ B > 0, ∀ x, |(realCoordinateDeriv 0)^[n] u x| ≤ B := by
    have hc : Continuous ((realCoordinateDeriv 0)^[n] u) :=
      Complex.continuous_re.comp (family_axis_iterate_smooth hu n).continuous
    obtain ⟨B,hB,h⟩ := (isCompact_univ.image hc).isBounded.exists_pos_norm_le
    exact ⟨B,hB,fun x => by
      simpa only [Real.norm_eq_abs] using h _ (mem_image_of_mem _ (mem_univ x))⟩
  induction N with
  | zero =>
    obtain ⟨B,hB,h⟩ := hb 0
    exact ⟨B,hB.le,fun k hk x => Nat.eq_zero_of_le_zero hk ▸ h x⟩
  | succ n ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB,h'⟩ := hb (n+1)
    refine ⟨max A B,hA.trans (le_max_left _ _),fun k hk x => ?_⟩
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact (h k (Nat.le_of_lt_succ hlt) x).trans (le_max_left _ _)
    · exact (h' x).trans (le_max_right _ _)

theorem AxialDerivativesBounded.sub {N : ℕ} {A B : ℝ} {u v : Cell → ℝ}
    (hU : AxialDerivativesBounded N A u) (hV : AxialDerivativesBounded N B v)
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ))) :
    AxialDerivativesBounded N (A+B) (u-v) := by
  intro k hk x
  rw [family_axis_iterate_sub hu hv,Pi.sub_apply]
  exact ((norm_sub_le ((realCoordinateDeriv 0)^[k] u x) ((realCoordinateDeriv 0)^[k] v x)).trans
    (add_le_add (hU k hk x) (hV k hk x)))

/-- A common positive floor is retained under a fixed optical chart,
independently of the varying profile. -/
theorem exists_axialOpticalTransportedProfile_common_floor
    (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ) (hJ : Continuous J) (hJpos : ∀ x, 0 < J x)
    {a : ℝ} (ha : 0 < a) :
    ∃ a' > 0, ∀ u : Cell → ℝ, (∀ x, a ≤ u x) →
      ∀ x, a' ≤ axialOpticalTransportedProfile ψ J u x := by
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hJ.continuousOn
  refine ⟨(J x₀)^2*a,mul_pos (sq_pos_of_pos (hJpos x₀)) ha,fun u hu x => ?_⟩
  change (J x₀)^2*a ≤ (J (displacementMap ψ x))^2*u (displacementMap ψ x)
  exact mul_le_mul (pow_le_pow_left₀ (hJpos x₀).le (hmin (mem_univ _)) 2)
    (hu _) ha.le (sq_nonneg _)

/-- Prepare the complete fixed-chart family using only the original
positive floor, four axial derivatives, and uniform transverse modal
convergence of the profile difference and its first axial derivative. -/
theorem prepare_fixedAxialOptical_family
    {ι : Type*} (l : Filter ι) (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀)
    (hper : Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hfloor : ∀ i x, a ≤ α i x) (hbudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (h0 : ∀ q : TransverseIndex,
      TendstoUniformly (fun i s => opticalTransverseSliceCoeff (α i-axialProfile a₀) s q) 0 l)
    (h1 : ∀ q : TransverseIndex, TendstoUniformly
      (fun i s => opticalTransverseSliceCoeff (realCoordinateDeriv 0 (α i-axialProfile a₀)) s q) 0 l)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (hGsym : ∀ y i j, G y i j = G y j i) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
    let f := axialOpticalHalfDensity D.ψ J
    let A (i : ι) := axialOpticalTransportedProfile D.ψ J (α i)
    let d (i : ι) := axialOpticalTransportedProfile D.ψ J (α i-axialProfile a₀)
    let W₀ := axialDensityCorrection (fun _ => κ) f
    let U (i : ι) := axialDensityCorrection (d i) f
    ∃ a' > 0, ∃ B' ≥ 0, 0 < κ ∧ DependsOnlyOnAxial W₀ ∧
      SmoothPeriodicScalar (fun x => (W₀ x : ℂ)) ∧
      (∀ i, SmoothPeriodicScalar (fun x => (A i x : ℂ)) ∧
        SmoothPeriodicScalar (fun x => (d i x : ℂ)) ∧
        SmoothPeriodicScalar (fun x => (U i x : ℂ)) ∧
        (∀ x, a' ≤ A i x ∧ A i x = κ+d i x) ∧
        AxialDerivativesBounded 4 B' (A i) ∧ AxialDerivativesBounded 4 B' (d i) ∧
        AxialDerivativesBounded 3 B' (U i)) ∧
      (∀ (n : ℤ) (q : TransverseIndex),
        Tendsto (fun i => mFourierCoeff (fun x => (d i x : ℂ)) (Fin.cases n q)) l (𝓝 0) ∧
        Tendsto (fun i => mFourierCoeff (fun x => (U i x : ℂ)) (Fin.cases n q)) l (𝓝 0)) ∧
      (∀ i, ∃ hV : BoundedPotential (W₀+U i), ∀ (k : Phase) (E : ℝ),
        Present (stationaryField (α i) G 0) k E ↔
          PresentWithPotential (stationaryField (A i) G 0) (potentialOperator (W₀+U i) hV) k E) := by
  dsimp only
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
  let f := axialOpticalHalfDensity D.ψ J
  let A (i : ι) := axialOpticalTransportedProfile D.ψ J (α i)
  let β (i : ι) := α i-axialProfile a₀
  let d (i : ι) := axialOpticalTransportedProfile D.ψ J (β i)
  let W₀ := axialDensityCorrection (fun _ => κ) f
  let U (i : ι) := axialDensityCorrection (d i) f
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjsm := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJlift := axialProfile_lift j hjper
  have hJs := axialProfile_smooth j hjper hjsm
  have hJpositive := axialProfile_positive j hjpos
  have hJsm : SmoothPeriodicScalar (fun x => (J x : ℂ)) := Complex.ofRealCLM.contDiff.comp hJs
  have hf := axialOpticalHalfDensity_smooth D.ψ D.smooth_inverse J hJs hJpositive
  have hfpos := axialOpticalHalfDensity_pos D.ψ J hJpositive
  have hlen := opticalLength_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hκ : 0 < κ := one_div_pos.mpr (sq_pos_of_pos hlen)
  have hκsmooth : SmoothPeriodicScalar (fun _ : Cell => (κ : ℂ)) := contDiff_const
  have hReference : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have hβ (i : ι) : SmoothPeriodicScalar (fun x => (β i x : ℂ)) := by
    simp only [β,Pi.sub_apply,Complex.ofReal_sub]
    exact (hα i).sub hReference
  have hAs (i : ι) := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J (α i) hJs (hα i)
  have hds (i : ι) := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J (β i) hJs (hβ i)
  have hUs (i : ι) := axialDensityCorrection_smooth (d i) f (hds i) hf hfpos
  obtain ⟨a',ha',hfloor'⟩ := exists_axialOpticalTransportedProfile_common_floor D.ψ J
    (Complex.continuous_re.comp hJsm.continuous) hJpositive ha
  obtain ⟨B₀,hB₀,hRefBudget⟩ := exists_axialDerivativesBounded_of_smooth hReference 4
  obtain ⟨K,hK,htransport⟩ := axialOpticalTransportedProfile_axialDerivativesBounded D hJlift hjpos hJsm 4
  obtain ⟨P,hP,hcorrection⟩ := axialDensityCorrection_axialDerivativesBounded 3 f hf hfpos
  let B₁ := K*(B+B₀)
  let B' := B₁+P*B₁
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  have hboundA (i : ι) : AxialDerivativesBounded 4 B' (A i) := by
    intro k hk x
    exact (htransport (α i) (hα i) hB (hbudget i) k hk x).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB₀) hK).trans (le_add_of_nonneg_right (by positivity)))
  have hboundd (i : ι) : AxialDerivativesBounded 4 B₁ (d i) :=
    htransport (β i) (hβ i) (add_nonneg hB hB₀) ((hbudget i).sub hRefBudget (hα i) hReference)
  have hboundU (i : ι) : AxialDerivativesBounded 3 B' (U i) := by
    intro k hk x
    exact (hcorrection (d i) (hds i) hB₁ (hboundd i) k hk x).trans (le_add_of_nonneg_left hB₁)
  have hSplit (i : ι) := fixedAxialOptical_correction_split a₀ ha₀ hper hpos (α i) (hα i)
  refine ⟨a',ha',B',hB',hκ,(fixedAxialOptical_correction_split a₀ ha₀ hper hpos (axialProfile a₀) hReference).1,
    axialDensityCorrection_smooth (fun _ => κ) f hκsmooth hf hfpos,?_,?_,?_⟩
  · intro i
    refine ⟨hAs i,hds i,hUs i,fun x => ⟨hfloor' (α i) (hfloor i) x,((hSplit i).2 x).1⟩,
      hboundA i,?_,hboundU i⟩
    intro k hk x
    exact (hboundd i k hk x).trans (le_add_of_nonneg_right (by positivity))
  · intro n q
    exact fixedAxialOptical_corrections_joint_fourier_tendsto_zero l a₀ ha₀ hper hpos α hα q (h0 q) (h1 q) n
  · intro i
    have he : axialDensityCorrection (A i) f = W₀+U i := funext fun x => ((hSplit i).2 x).2
    rw [← he]
    exact fixedAxialOptical_present_iff a₀ ha₀ hper hpos (α i) (hα i) G hG hGsym

end PeriodicAcoustic.Class39

