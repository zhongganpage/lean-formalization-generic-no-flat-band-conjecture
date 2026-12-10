import PeriodicAcoustic.Class41LayeredLowEnergyPhaseSelection
import PeriodicAcoustic.Class41ShiftedCircleCenterCount

/-! The low-energy variational count and high-energy optical estimate
give a common phase for the physical layered shell at every energy. -/

noncomputable section

open Filter UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- For a fixed finite family of nonzero fast modes and a fixed
dangerous-window constant, all sufficiently large winding degrees admit
a simultaneous good transverse phase at every nonnegative energy. -/
theorem eventually_layeredWindingGoodPhase
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {a Bmax Fhi L D : ℝ}
    (ha : 0 < a) (hBa : ∀ z, a ≤ B z) (hFa : ∀ z, a ≤ F z)
    (hBmax : ∀ z, B z ≤ Bmax) (hFmax : ∀ z, F z ≤ Fhi)
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    (R : Finset (Fin 4 → ℤ)) (hR : ∀ n ∈ R, n 0 ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ E ≥ (0:ℝ), ∃ (b : TransversePhase) (d : ℝ), 0 ≤ d ∧
      ∃ hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a,
        E+L < d*(2*Real.pi)^2 ∧
        ∀ n ∈ R, ∀ m : ℤ,
          |b 0+2*Real.pi*(m:ℝ)+(2*Real.pi*(windingCharacterIndex N n 1:ℝ))/2| ≤
            D*Real.sqrt (E+L+1)/N →
          (firstChannelL2Projection m).comp
            (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
              hG hGsym d ha hell b 0 E L 0).starProjection = 0 := by
  refine eventually_layeredWindingGoodPhase_of_smoothCircleCount B F hB hF hBs hFs ha hBa hFa
    hBmax hFmax hL hD hG hGsym hG₀ R hR ?_
  intro V U hV hU hVs hUs L' C W hL' hC hW
  obtain ⟨K,hK,hCount⟩ := exists_uniform_shiftedCircle_center_count 1 zero_lt_one
    V U hV hU hVs hUs hL' hC hW
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  intro e q hq
  exact hCount N e q 0 (by exact_mod_cast hN) hq

end PeriodicAcoustic.Class41
