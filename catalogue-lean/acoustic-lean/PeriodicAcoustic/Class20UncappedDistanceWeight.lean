import PeriodicAcoustic.Class20BoundedFourierArray
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Removing the cap in the exponential Fourier weight preserves
the global square-summable bound. -/

noncomputable section

open Set Metric
open scoped ENNReal

namespace PeriodicAcoustic.Class20

variable {Γ : Type*} [PseudoMetricSpace Γ]

/-- An estimate independent of the cap gives the same bound for the
uncapped weighted Fourier vector. -/
theorem exists_uncappedDistanceWeight {S : Set Γ} (w : ℝ)
    (u : FourierCoefficients Γ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ cap : ℝ, 0 ≤ cap → ∃ v : FourierCoefficients Γ,
      ‖v‖ ≤ C ∧ ∀ n : Γ, v n = (cappedDistanceWeight S w cap n : ℂ)*u n) :
    ∃ v : FourierCoefficients Γ, ‖v‖ ≤ C ∧
      ∀ n : Γ, v n = (Real.exp (w*infDist n S) : ℂ)*u n := by
  classical
  let φ (n : Γ) := (Real.exp (w*infDist n S) : ℂ)*u n
  have hFinite (s : Finset Γ) : (∑ n ∈ s, ‖φ n‖^2) ≤ C^2 := by
    let cap := ∑ n ∈ s, infDist n S
    have hCap : 0 ≤ cap := Finset.sum_nonneg (fun _ _ => infDist_nonneg)
    obtain ⟨v,hv,hEq⟩ := hBound cap hCap
    have hCoe (n : Γ) (hn : n ∈ s) : φ n = v n := by
      have hLe : infDist n S ≤ cap :=
        Finset.single_le_sum (f := fun n => infDist n S) (fun _ _ => infDist_nonneg) hn
      rw [hEq n,cappedDistanceWeight_eq_of_le hLe]
    have hSum : Summable (fun n => ‖v n‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
        (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp v.property
    calc
      _ = ∑ n ∈ s, ‖v n‖^2 := Finset.sum_congr rfl (fun n hn => by rw [hCoe n hn])
      _ ≤ ∑' n, ‖v n‖^2 := hSum.sum_le_tsum s (fun _ _ => sq_nonneg _)
      _ = ‖v‖^2 := by
        symm
        simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) v
      _ ≤ C^2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hSum : Summable (fun n => ‖φ n‖^2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hFinite
  let v : FourierCoefficients Γ := ⟨φ, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hSum)⟩
  refine ⟨v,?_,fun n => rfl⟩
  apply (sq_le_sq₀ (norm_nonneg _) hC).mp
  calc
    ‖v‖^2 = ∑' n, ‖v n‖^2 := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
        lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) v
    _ ≤ C^2 := Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hFinite

end PeriodicAcoustic.Class20
