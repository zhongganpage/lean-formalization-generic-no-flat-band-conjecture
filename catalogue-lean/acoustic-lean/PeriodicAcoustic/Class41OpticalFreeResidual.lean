import PeriodicAcoustic.Class38LayeredCoefficientShell
import PeriodicAcoustic.Class41EnergyOpticalPhases

/-! A normalized channel with a nonzero coefficient solution and bounded
scalar correction must lie in the folded free resonant phase set. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class41

open Class38

/-- The free spectral distance at the energy of a nonzero state is at
most any prescribed strict upper bound on the correction norm. -/
theorem exists_diagonal_mode_near_of_residual_zero {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (d : ι → ℝ) (W : H →L[ℂ] H)
    (E : ℝ) {L : ℝ} (hL : ‖W‖ < L) {u : H} (hu : u ≠ 0)
    (hrow : DiagonalResidualRow b d W E u 0) :
    ∃ j, |d j-E| ≤ L := by
  by_contra! hn
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans hL.le
  have hcoeff (i : ι) : L*‖b.repr u i‖ ≤ ‖b.repr (W u) i‖ := by
    have he := hrow i
    have hh : -b.repr (W u) i = ((d i-E : ℝ) : ℂ)*b.repr u i := by
      simp only [map_zero,lp.coeFn_zero,Pi.zero_apply] at he
      linear_combination -he
    rw [← norm_neg (b.repr (W u) i),hh,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hn i).le (norm_nonneg _)
  have hxy : ‖(L:ℂ) • b.repr u‖ ≤ ‖b.repr (W u)‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    simpa only [lp.coeFn_smul,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hL₀] using hcoeff i
  have hbound : L*‖u‖ ≤ ‖W u‖ := by
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL₀,
      LinearIsometryEquiv.norm_map] using hxy
  exact (not_lt_of_ge (hbound.trans (W.le_opNorm u)))
    (mul_lt_mul_of_pos_right hL (norm_pos_iff.mpr hu))

/-- The optical width estimate applies directly to a set of nonzero
solutions of the normalized coefficient equation. -/
theorem volume_layeredEnergy_coefficientRows_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℤ ℂ H) (F B : ℝ → ℝ) {Bmax Flo Fhi p L q E : ℝ}
    (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hp : 0 < p)
    (hL : 0 ≤ L) (hE : 0 < E) (hq : q^2*Bmax ≤ E/2) (hLarge : 4*Fhi*L ≤ E)
    (S : Set ℝ) :
    let e := E*opticalLength F (layeredEnergyWeight B (q^2/E))^2
    (∀ η ∈ S, η ∈ Ioc 0 p ∧ ∃ (W : H →L[ℂ] H) (u : H), ‖W‖ < L ∧ u ≠ 0 ∧
        DiagonalResidualRow b (fun j => (η+p*(j:ℝ))^2) W e u 0) →
      volume S ≤ ENNReal.ofReal (2*L/Real.sqrt (E/(4*Fhi))) := by
  dsimp only
  intro hS
  refine (measure_mono ?_).trans
    (volume_layeredEnergy_freePhases_le F B hF hB hFlo hFbounds hB0 hBmax hp hL hE hq hLarge)
  intro η hη
  obtain ⟨hBox,W,u,hW,hu,hRow⟩ := hS η hη
  exact ⟨hBox,exists_diagonal_mode_near_of_residual_zero b _ W _ hW hu hRow⟩

end PeriodicAcoustic.Class41
