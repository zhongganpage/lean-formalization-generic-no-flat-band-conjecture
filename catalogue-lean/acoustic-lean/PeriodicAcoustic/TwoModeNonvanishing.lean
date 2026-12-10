import PeriodicAcoustic.AxialHalfShell

/-! Haar-null level sets for characters with a unit coordinate, and the
resulting nonvanishing statement for two-mode Fourier polynomials. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem circleFourier_ne_zero (n : ℤ) (x : UnitAddCircle) : fourier n x ≠ 0 := by
  rw [fourier_apply]
  exact Circle.coe_ne_zero _

private theorem character_ne_zero (n : Index) (x : Cell) : mFourier n x ≠ 0 := by
  change (∏ j, fourier (n j) (x j)) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr fun j _ => circleFourier_ne_zero (n j) (x j)

private theorem circleFourier_injective_of_natAbs_one (n : ℤ) (hn : n.natAbs = 1) :
    Function.Injective (fourier n : UnitAddCircle → ℂ) := by
  have hinj : Function.Injective (fourier 1 : UnitAddCircle → ℂ) := by
    intro x y h
    rw [fourier_one,fourier_one] at h
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.coe_injective h)
  have hs : n = 1 ∨ n = -1 := by omega
  rcases hs with rfl | rfl
  · exact hinj
  · intro x y h
    simp only [fourier_neg] at h
    exact hinj (star_injective h)

/-- If a frequency has one coordinate equal to `±1`, a prescribed complex
value of its character is attained on a Haar-null set. -/
theorem ae_mFourier_ne_of_unit_coordinate (n : Index) (j : Fin 3) (hj : (n j).natAbs = 1)
    (z : ℂ) : ∀ᵐ x ∂(volume : Measure Cell), mFourier n x ≠ z := by
  let U := UnitAddCircle
  let μ : Measure U := volume
  let ν : Measure (Fin 2 → U) := volume
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure AddCircle.haarAddCircle
    infer_instance
  let : NullSingletonClass μ := ⟨fun y => by
    change AddCircle.haarAddCircle (T := 1) {y} = 0
    have hnorm := AddCircle.volume_eq_smul_haarAddCircle (T := 1)
    simp only [ENNReal.ofReal_one,one_smul] at hnorm
    have hy := AddCircle.volume_closedBall (T := 1) (x := y) 0
    simpa [hnorm] using hy⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => U) j
  have he : MeasurePreserving e (volume : Measure Cell) (μ.prod ν) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => U) j
  have hm : Measurable fun y : U × (Fin 2 → U) => mFourier n (e.symm y) :=
    (mFourier n).continuous.measurable.comp e.symm.measurable
  have hs : MeasurableSet {y : U × (Fin 2 → U) | mFourier n (e.symm y) ≠ z} :=
    (measurableSet_eq_fun hm measurable_const).compl
  have hsections : ∀ y : Fin 2 → U, ∀ᵐ t ∂μ, mFourier n (e.symm (t,y)) ≠ z := by
    intro y
    have hfac (t : U) : mFourier n (e.symm (t,y)) =
        fourier (n j) t * ∏ i : Fin 2, fourier (n (j.succAbove i)) (y i) := by
      change (∏ i : Fin 3, fourier (n i) (e.symm (t,y) i)) = _
      rw [j.prod_univ_succAbove]
      simp [e]
    have hinj : Function.Injective fun t : U => mFourier n (e.symm (t,y)) := by
      intro t s h
      simp only [hfac] at h
      apply circleFourier_injective_of_natAbs_one _ hj
      exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => circleFourier_ne_zero _ _) h
    by_cases h : ∃ t : U, mFourier n (e.symm (t,y)) = z
    · obtain ⟨s, hs'⟩ := h
      have hnull : ∀ᵐ t ∂μ, t ≠ s := ae_iff.mpr (by simp)
      filter_upwards [hnull] with t ht htz
      exact ht (hinj (htz.trans hs'.symm))
    · exact Filter.Eventually.of_forall fun t htz => h ⟨t,htz⟩
  have hprod : ∀ᵐ y ∂μ.prod ν, mFourier n (e.symm y) ≠ z :=
    (Measure.ae_prod_iff_ae_ae hs).mpr ((Measure.ae_ae_comm hs).mpr
      (Filter.Eventually.of_forall hsections))
  simpa only [e.symm_apply_apply] using he.quasiMeasurePreserving.ae hprod

/-- A nonzero first coefficient and a unit coordinate in the difference
of the mode labels suffice for the two-mode polynomial to be nonzero a.e. -/
theorem ae_two_mode_polynomial_ne_zero (n m : Index) (j : Fin 3)
    (hj : ((m-n) j).natAbs = 1) (c d : ℂ) (hc : c ≠ 0) :
    ∀ᵐ x ∂(volume : Measure Cell), c * mFourier n x + d * mFourier m x ≠ 0 := by
  by_cases hd : d = 0
  · exact Filter.Eventually.of_forall fun x => by
      simpa only [hd,zero_mul,add_zero] using mul_ne_zero hc (character_ne_zero n x)
  · filter_upwards [ae_mFourier_ne_of_unit_coordinate (m-n) j hj (-c/d)] with x hx hz
    have hm : mFourier m x = mFourier (m-n) x * mFourier n x := by
      rw [← mFourier_add,sub_add_cancel]
    rw [hm,← mul_assoc,← add_mul] at hz
    have hs := (mul_eq_zero.mp hz).resolve_right (character_ne_zero n x)
    apply hx
    apply (eq_div_iff hd).mpr
    linear_combination hs

end PeriodicAcoustic
