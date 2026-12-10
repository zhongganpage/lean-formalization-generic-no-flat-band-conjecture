import PeriodicAcoustic.Class22FastRiccati
import PeriodicAcoustic.Class21CoefficientDecay

/-! The fixed optical Fourier bound keeps its constant after narrowing
the axial strip for fast winding and reserving a positive angular margin. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class21

theorem anisotropicAnalyticWeight_mono
    {v w : ℝ} {η γ : Fin 2 → ℝ} (hAx : v ≤ w) (hAng : ∀ j, η j ≤ γ j)
    (n : Index) : anisotropicAnalyticWeight v η n ≤ anisotropicAnalyticWeight w γ n := by
  have hT : transverseWeight η n ≤ transverseWeight γ n :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAng j) (abs_nonneg _)
  have hL : 0 ≤ axialLength n := abs_nonneg _
  unfold anisotropicAnalyticWeight
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right hAx hL) hT))
    (by positivity)

theorem anisotropicAnalyticNorm_le_of_width_le
    {X : Type*} [SeminormedAddCommGroup X] (F : Index → X)
    {v w : ℝ} {η γ : Fin 2 → ℝ} (hAx : v ≤ w) (hAng : ∀ j, η j ≤ γ j)
    (hS : Summable (fun n => anisotropicAnalyticWeight w γ n*‖F n‖)) :
    Summable (fun n => anisotropicAnalyticWeight v η n*‖F n‖) ∧
      anisotropicAnalyticNorm v η F ≤ anisotropicAnalyticNorm w γ F := by
  have hW (n : Index) : anisotropicAnalyticWeight v η n*‖F n‖ ≤
      anisotropicAnalyticWeight w γ n*‖F n‖ :=
    mul_le_mul_of_nonneg_right (anisotropicAnalyticWeight_mono hAx hAng n) (norm_nonneg _)
  have hs := hS.of_nonneg_of_le
    (fun n => mul_nonneg (anisotropicAnalyticWeight_nonneg _ _ n) (norm_nonneg _)) hW
  exact ⟨hs,hs.tsum_le_tsum hW hS⟩

end PeriodicAcoustic.Class21

namespace PeriodicAcoustic.Class70

open Class21

theorem exists_fastOpticalWeightMargins
    {X : Type*} [SeminormedAddCommGroup X] (F : Index → X)
    (w a : ℝ) (γ K : Fin 2 → ℝ)
    (hw : 0 < w) (ha : 0 < a) (hγ : ∀ j, 0 < γ j) (hK : ∀ j, 0 ≤ K j)
    (hS : Summable (fun n => anisotropicAnalyticWeight w γ n*‖F n‖)) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ v > 0, v < a/(N : ℝ) ∧ ∃ η : Fin 2 → ℝ,
        (∀ j, 0 < η j ∧ K j/(N : ℝ) < η j ∧ η j ≤ γ j) ∧
        Summable (fun n => anisotropicAnalyticWeight v η n*‖F n‖) ∧
        anisotropicAnalyticNorm v η F ≤ anisotropicAnalyticNorm w γ F := by
  obtain ⟨N₀,hN₀,hMargin⟩ := Class22.exists_fastGauge_width_margin K γ hγ
  refine ⟨N₀,hN₀,fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN₀.trans_le hN
  let v := min w (a/(N : ℝ))/2
  let η (j : Fin 2) := K j/(N : ℝ)+γ j/2
  have hv₀ : 0 < min w (a/(N : ℝ)) := lt_min hw (div_pos ha hN')
  have hvW : v ≤ w := (half_lt_self hv₀).le.trans (min_le_left _ _)
  have hvA : v < a/(N : ℝ) := (half_lt_self hv₀).trans_le (min_le_right _ _)
  have hη (j : Fin 2) : 0 < η j ∧ K j/(N : ℝ) < η j ∧ η j ≤ γ j := by
    have hm := hMargin N hN j
    have hk := div_nonneg (hK j) hN'.le
    dsimp only [η]
    constructor
    · linarith only [hγ j,hk]
    · constructor <;> linarith only [hγ j,hm]
  exact ⟨v,half_pos hv₀,hvA,η,hη,
    anisotropicAnalyticNorm_le_of_width_le F hvW (fun j => (hη j).2.2) hS⟩

end PeriodicAcoustic.Class70

