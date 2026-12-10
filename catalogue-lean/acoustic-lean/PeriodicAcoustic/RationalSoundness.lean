import PeriodicAcoustic.ResidualInterval
import PeriodicAcoustic.RationalResidual

/-! Soundness of the executable rational residual checker for the weak
Bloch fibre of the materialized tensor. -/

namespace PeriodicAcoustic.RationalTensor

theorem rows_eq_residualRows (A : RationalTensor) (Y F : Finset Index) :
    A.rows Y F = A.toTrig.residualRows Y F := rfl

/-- A successful certificate excludes the physical energy when its proposed
ellipticity lower bound holds for the tensor. -/
theorem omitted_of_passes (A : RationalTensor) (q : Fin 3 → ℚ) (s a : ℚ) (K : ℕ)
    (F T : Finset Index) (U : Index → Index → ℚ)
    (hell : RealElliptic A.toTrig.field a) (h : A.passes q s a K F T U = true) :
    ¬ Present A.toTrig.field (physicalPhase (realPhase q)) (4 * Real.pi ^ 2 * s) := by
  obtain ⟨ha, hq, hrows, hstrict⟩ := (A.passes_iff q s a K F T U).mp h
  apply A.toTrig.omitted_of_residual (realPhase q) s a K F T (fun j n => (U j n : ℂ))
    (by exact_mod_cast ha) hell
  · intro j
    dsimp only [realPhase]
    simpa using (Rat.cast_le (K := ℝ)).mpr (hq j)
  · rwa [← rows_eq_residualRows]
  · rw [frobenius_cast]
    simpa using (Rat.cast_lt (K := ℝ)).mpr hstrict

/-- With a fixed trial matrix, passing the rational tests at two endpoints
excludes every real energy between them after physical scaling. -/
theorem omitted_of_endpoint_passes (A : RationalTensor) (q : Fin 3 → ℚ) (L H a : ℚ)
    (K : ℕ) (F T : Finset Index) (U : Index → Index → ℚ)
    (hell : RealElliptic A.toTrig.field a)
    (hL : A.passes q L a K F T U = true) (hH : A.passes q H a K F T U = true)
    (s : ℝ) (hsL : (L : ℝ) ≤ s) (hsH : s ≤ H) :
    ¬ Present A.toTrig.field (physicalPhase (realPhase q)) (4 * Real.pi ^ 2 * s) := by
  obtain ⟨ha, hq, hrows, h₁⟩ := (A.passes_iff q L a K F T U).mp hL
  obtain ⟨_, _, _, h₂⟩ := (A.passes_iff q H a K F T U).mp hH
  apply A.toTrig.omitted_of_residual_endpoints (realPhase q) a K F T (fun j n => (U j n : ℂ))
    (by exact_mod_cast ha) hell _ _ _ _ hsL hsH
  · intro j
    dsimp only [realPhase]
    simpa using (Rat.cast_le (K := ℝ)).mpr (hq j)
  · rwa [← rows_eq_residualRows]
  · rw [frobenius_cast]
    simpa using (Rat.cast_lt (K := ℝ)).mpr h₁
  · rw [frobenius_cast]
    simpa using (Rat.cast_lt (K := ℝ)).mpr h₂

end PeriodicAcoustic.RationalTensor
