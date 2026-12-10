import PeriodicAcoustic.Class42WoundAxialRegularity
import PeriodicAcoustic.Class42WoundResolvent
import PeriodicAcoustic.Class43FastAxialBounds

/-! The compact-window result in the original Cartesian coordinates,
with the uniform axial increment bound derived from the smooth profile. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- Only the axial entry of the reference field is changed by the
literal double-transverse winding. -/
def woundAxialField (A₀ : Field) (β : TransverseFastCell → ℝ) (N : ℕ) : Field :=
  fun x i j => A₀ x i j +
    if i = 0 ∧ j = 0 then β (transverseFastPoint x (N • transversePoint x)) else 0

/-- Fixed positive conductivity floor and a compact set of nonnegative
energies omitted phase-wise by the reference give a finite panel for
all sufficiently rapid windings. -/
theorem exists_wound_original_coordinate_finite_omitting_panel
    (A₀ : Field) (hA₀ : ∀ i j, Continuous fun x => A₀ x i j)
    (hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
    (hAx₀ : SmoothPeriodicScalar (fun x => (A₀ x 0 0 : ℂ)))
    (hStatic : ∀ t : ℝ, ∀ x : Cell, ∀ i j, ¬ (i = 0 ∧ j = 0) →
      A₀ (x + coordinateShift 0 t) i j = A₀ x i j)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {a : ℝ} (ha : 0 < a) (hell₀ : RealElliptic A₀ a)
    (hell : ∀ N, RealElliptic (woundAxialField A₀ β N) a)
    (I : Set ℝ) (hI : IsCompact I) (hI₀ : I ⊆ Ici 0) (hbase : NoFlatOn A₀ I) :
    ∃ F : Finset Phase, ∀ᶠ N : ℕ in atTop, ∀ E ∈ I, ∃ k ∈ F, ¬ Present (woundAxialField A₀ β N) k E := by
  let d (N : ℕ) (x : Cell) := β (transverseFastPoint x (N • transversePoint x))
  have hDSmooth (N : ℕ) : SmoothPeriodicScalar (fun x => (d N x : ℂ)) :=
    transverseFastWinding_smooth hβ N
  have hD (N : ℕ) : Continuous (d N) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp (hDSmooth N).continuous
  have hA (N : ℕ) : BoundedField (woundAxialField A₀ β N) := by
    apply continuous_boundedField
    intro i j
    by_cases hij : i = 0 ∧ j = 0
    · simp only [woundAxialField,ite_eq_left hij]
      change Continuous ((fun x : Cell => A₀ x i j) + d N)
      exact (hA₀ i j).add (hD N)
    · simpa only [woundAxialField,ite_eq_right hij,add_zero] using hA₀ i j
  have hDeriv₀ : Continuous (realCoordinateDeriv 0 (fun x => A₀ x 0 0)) := by
    have hh := (hAx₀.coordinateDerivative 0).continuous
    rw [coordinateDeriv_ofReal _ hAx₀] at hh
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp hh
  obtain ⟨L,hL,hLbound⟩ := (isCompact_range hDeriv₀).isBounded.exists_pos_norm_le
  obtain ⟨B,hB,_,hBbound⟩ := exists_transverseFastAxialDerivativesBounded hβ 1
  have hInc₀ (t : ℝ) (x : Cell) :
      |A₀ (x+coordinateShift 0 t) 0 0-A₀ x 0 0| ≤ L*|t| := by
    refine axialScalar_increment_le_of_deriv_le _ L hAx₀ (fun x => ?_) t x
    rw [coordinateDeriv_ofReal _ hAx₀,Complex.norm_real]
    simpa only [Real.norm_eq_abs] using hLbound _ (mem_range_self x)
  have hInc (N : ℕ) (t : ℝ) (x : Cell) : |d N (x+coordinateShift 0 t)-d N x| ≤ B*|t| := by
    refine axialScalar_increment_le_of_deriv_le _ B (hDSmooth N) (fun x => ?_) t x
    rw [coordinateDeriv_ofReal _ (hDSmooth N),Complex.norm_real,Real.norm_eq_abs]
    simpa only [Function.iterate_one] using hBbound N 1 le_rfl x
  have hLip₀ : AxialEntryLipschitz A₀ (L+B) := fun t x =>
    ⟨(hInc₀ t x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (abs_nonneg _)),
      hStatic t x⟩
  have hLip (N : ℕ) : AxialEntryLipschitz (woundAxialField A₀ β N) (L+B) := by
    intro t x
    refine ⟨?_,?_⟩
    · have he : woundAxialField A₀ β N (x+coordinateShift 0 t) 0 0-woundAxialField A₀ β N x 0 0 =
          (A₀ (x+coordinateShift 0 t) 0 0-A₀ x 0 0) + (d N (x+coordinateShift 0 t)-d N x) := by
        simp only [woundAxialField,d,and_self,ite_true]
        ring
      rw [he,add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hInc₀ t x) (hInc N t x))
    · intro i j hij
      simp only [woundAxialField,ite_eq_right hij,add_zero,hStatic t x i j hij]
  have hβCont : Continuous β :=
    transverseFastProjection_quotient.continuous_iff.mpr hβ.continuous
  have hLB : 0 ≤ L+B := add_nonneg hL.le hB
  have hc : 0 < min 1 a := lt_min zero_lt_one ha
  have hC : 0 < (1+(L+B)/min 1 a)/min 1 a := div_pos (by positivity) hc
  exact exists_wound_finite_omitting_panel
    A₀ (continuous_boundedField hA₀) hs₀ (woundAxialField A₀ β) hA ha ha
    hell₀ hell β hβCont hMean d (fun N => continuous_boundedPotential (hD N))
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) hC
    (axialResolventRegularity_of_axialEntryLipschitz (continuous_boundedField hA₀) ha hell₀ hLB hLip₀)
    (fun N => axialResolventRegularity_of_axialEntryLipschitz (hA N) ha (hell N) hLB (hLip N))
    I hI hI₀ hbase

end PeriodicAcoustic.Class42
