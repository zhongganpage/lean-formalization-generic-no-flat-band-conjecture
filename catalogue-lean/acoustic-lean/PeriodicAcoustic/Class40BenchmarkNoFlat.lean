import PeriodicAcoustic.Class40BenchmarkFourier
import PeriodicAcoustic.Class40ZeroSlopeHighEnergy

/-! The literal fixed-scale benchmark uses the verified zero-slope
high-energy stability and its single-harmonic reference. -/

noncomputable section

open Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- No high-energy assumption is needed for the benchmark at any fixed
constant positive definite transverse matrix. -/
theorem benchmarkField_allEnergy_small
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    {a : ℝ} (ha : 0 < a)
    (hG : ∀ v : TransversePhase, a*(v 0^2+v 1^2) ≤ transverseQuadratic G v) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → NoFlatOn (benchmarkField G ε) univ := by
  apply benchmarkField_allEnergy_small_of_uniform_highEnergy G hGsym ha hG
  have hs := benchmarkProfile_smooth 0
  obtain ⟨B,hB,hBudget⟩ := exists_axialDerivativesBounded_of_smooth hs 4
  have hFloor (x : Cell) : (3/100 : ℝ) ≤ benchmarkProfile 0 x := by
    simpa only [abs_zero,sub_zero] using benchmarkProfile_floor 0 x
  obtain ⟨ε,hε,M,hM⟩ := exists_highEnergy_smallError_noFlatOn_of_constant_transverse G hGsym ha hG
    (benchmarkProfile 0) hs (by norm_num) hB hFloor hBudget
  exact ⟨ε,hε,M,fun p hp hb E hE => hM p hp hb E (mem_Ici.mpr (mem_Ioi.mp hE).le)⟩

end PeriodicAcoustic.Class40

