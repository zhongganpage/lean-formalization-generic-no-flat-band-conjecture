import PeriodicAcoustic.Class65MiddleAnalyticChecks
import PeriodicAcoustic.Class65PointSixHighEnergy

/-! The finite-inertia rows are the remaining premise for assembling the
exact middle interval with the verified height-six high-energy range. -/

namespace PeriodicAcoustic.Class65

open Set

def MiddleInertiaRowsExclude : Prop :=
  ∀ r ∈ middleWindowRows, r.isAnalytic = false → ∀ e ∈ r.energies,
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e)

theorem not_flat_of_normalizedMiddleWindow (hInertia : MiddleInertiaRowsExclude)
    {e : ℝ} (he : e ∈ Icc (1238/100) (1264102/100)) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  obtain ⟨r,hr,he⟩ := exists_middleWindowRow_of_energy e he
  cases ha : r.isAnalytic with
  | false => exact hInertia r hr ha e he
  | true => exact not_flat_of_middleWindow_analytic_row r hr ha he

theorem noFlatOn_middle_and_high_of_inertia_rows (hInertia : MiddleInertiaRowsExclude) :
    NoFlatOn Class49.tensor.field (Ici (Class56.physicalScale*(1238/100))) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  by_cases hHigh : 50372*Real.pi^2 ≤ E
  · exact (noFlatOn_iff_not_flat _ _).mp DetuningRegime.noFlatOn_six_highEnergy E hHigh
  · have hScale : 0 < Class56.physicalScale := by unfold Class56.physicalScale; positivity
    have hMidHigh : E ≤ Class56.physicalScale*(1264102/100) := by
      have hEdge : Class56.physicalScale*(12593 : ℝ) = 50372*Real.pi^2 := by
        unfold Class56.physicalScale
        ring
      refine (lt_of_not_ge hHigh).le.trans ?_
      rw [← hEdge]
      exact mul_le_mul_of_nonneg_left (by norm_num : (12593 : ℝ) ≤ 1264102/100) hScale.le
    let e := E/Class56.physicalScale
    have hEq : Class56.physicalScale*e = E := mul_div_cancel₀ _ hScale.ne'
    have he : e ∈ Icc (1238/100) (1264102/100) := by
      refine ⟨(le_div_iff₀ hScale).mpr ?_,(div_le_iff₀ hScale).mpr ?_⟩
      · simpa only [mul_comm] using (Set.mem_Ici.mp hE)
      · simpa only [mul_comm] using hMidHigh
    rw [← hEq]
    exact not_flat_of_normalizedMiddleWindow hInertia he

end PeriodicAcoustic.Class65
